from pathlib import Path
import hashlib
import json
import re
import zipfile

import sys
root = Path(__file__).resolve().parent
results = root / ('evidence' if '--published' in sys.argv else '_build')
manifest = json.loads((results / 'build_manifest.json').read_text(encoding='utf8'))
mods = manifest['modules']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reported = {}
texts = []
warnings = 0
for name, entry in mods.items():
    source = root / (name + '.lean')
    src = source.read_bytes()
    assert hashlib.sha256(src).hexdigest() == entry['source_sha256'], name
    assert not re.search(rb'\b(sorry|admit|axiom|sorryAx|native_decide)\b', src), name
    for dep, sha in entry['dependencies'].items():
        assert mods[dep]['olean_sha256'] == sha, (name, dep)
    obj = results / 'build' / (name + '.olean')
    if obj.exists():
        assert hashlib.sha256(obj.read_bytes()).hexdigest() == entry['olean_sha256'], name
    log = (results / 'logs' / (name + '.log')).read_text(encoding='utf8')
    assert 'error:' not in log and 'sorryAx' not in log, name
    warnings += log.count('warning:')
    outputs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log)
    assert len(outputs) == len(re.findall(rb'^#print axioms ', src, re.M)), name
    for declaration, dependencies in outputs:
        assert set(dependencies.split(', ')) <= allowed, declaration
        reported[declaration] = dependencies
    if outputs:
        texts.append(log)
required = [
    'MSS.Unit.threeExact','MSS.PL.arbitraryKinks','MSS.BundleCone.generators',
    'MSS.BundleCone.orderedConcave','MSS.BundleCone.convexOpen','MSS.BundleCone.concaveOpen',
    'MSS.Variation.reportGrid','MSS.Variation.zeroVariation','MSS.Variation.fourCurve',
    'MSS.Variation.Repeated.forceTurns','MSS.Incidence.oddCount','MSS.Incidence.evenCount',
    'MSS.Variation.allGrid','MSS.Variation.freeGrid','MSS.Variation.sharedGrid',
    'MSS.Binary.transfer',
    'MSS.Binary.two',
    'MSS.Binary.fixedMin',
    'MSS.Binary.lower8',
    'MSS.Binary.exclude8',
    'MSS.Binary.exactEight',
    'MSS.Binary.exactFour',
    'MSS.Binary.exactFixed',
    'MSS.Volume.binaryShare',
    'MSS.Volume.proposition6',
    'MSS.Volume.bestCoverage',
    'MSS.Volume.table4',
    'MSS.Volume.fullCorollary2',
    'MSS.Volume.robustVolume',
    'MSS.Volume.corollary2',
    'MSS.Volume.denominator',
    'MSS.Binary.strictNull',
    'MSS.Binary.strictPattern',
    'MSS.retention_iff','MSS.fourth_iff','MSS.cutoff','MSS.Posted.binary_iff',
    'MSS.Space.finiteMenu','MSS.Posted.upper','MSS.Posted.optimal','MSS.Posted.table',
    'MSS.Posted.simplex','MSS.Posted.integratedShare','MSS.Posted.slice',
    'MSS.Posted.robustShare','MSS.Posted.detected',
    'MSS.Unit.reportIdentification','MSS.Unit.quotientPath',
    'MSS.BundleCone.convexCriterion','MSS.BundleCone.concaveCriterion',
    'MSS.Variation.identicalBudgets','MSS.Variation.Repeated.minimum']
assert all(d in reported for d in required), set(required)-reported.keys()
summary = f'{len(mods)} verified module sources, {len(reported)} distinct audited declarations, {warnings} Lean warnings.\n'
print(summary, end='')
if '--published' not in sys.argv:
    (results/'verification.txt').write_text(summary,encoding='utf8')
    (results/'types.txt').write_text('\n'.join(texts),encoding='utf8')
