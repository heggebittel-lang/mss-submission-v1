"""Cross-check Lean sources, their complete import graph, and compiler evidence."""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import re
import sys

from lean_project import (
    AUDIT, SCHEMA, TOOLCHAIN, VERSION, check, closure, command, obj,
    parent_entries, put, replay_spec, sha, source,
)

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
EMPTY_HASH = hashlib.sha256(b'').hexdigest()
BANNED = re.compile(r'\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*(?:axiom|constant)\s', re.M)
PRINTED = re.compile(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.M)
SCANNED = re.compile(r'^Module (\S+) checked ([0-9]+) theorem constants$', re.M)
REQUIRED = {
    'formalization': """
        MSS.Variation.Repeated.Goods.proposition5 MSS.Variation.Repeated.forceV
        MSS.Variation.V_zero MSS.Unit.proposition1 MSS.Unit.values_iff
        MSS.Volume.table4Prices MSS.Volume.figure2 MSS.Volume.sharesAt
        MSS.Variation.exactV MSS.Variation.V_eq MSS.Variation.liftObservation
        MSS.Design.theorem3and5Open MSS.Design.uniqueReport MSS.Design.universalBox
        MSS.Variation.sampleUtility MSS.Design.theorem3and5 MSS.Geometric.bundleSchedule
        MSS.Utility.positivePartial MSS.Variation.depthCap MSS.Binary.signVotes
        MSS.PL.shared MSS.PL.full MSS.PL.goodSpecific MSS.PL.additiveTest MSS.PL.theorem1
        MSS.PL.arbitraryKinks MSS.PL.singletonRatios MSS.PL.inclusionOnly MSS.PL.unitRows_iff
        MSS.Unit.threeExact MSS.Unit.reportIdentification MSS.Unit.quotientPath MSS.Unit.incomparable
        MSS.BundleCone.generators MSS.BundleCone.orderedConcave MSS.BundleCone.convexOpen
        MSS.BundleCone.concaveOpen MSS.BundleCone.convexCriterion MSS.BundleCone.concaveCriterion
        MSS.BundleCone.proposition3 MSS.PL.Four.proposition4 MSS.PL.Four.theorem4
        MSS.PL.Four.normalizedRange MSS.PL.Four.peak_iff MSS.PL.Four.samRatios
        MSS.OpenCosts.tableOpen MSS.OpenCosts.twoEmpty MSS.PL.Gifts.tiedNodes
        MSS.Three.rawEight MSS.Three.commonPrizes MSS.Three.gainBounds MSS.curvatureFloor
        MSS.Space.zeroSaturation MSS.Space.endogenous MSS.Space.noSingle MSS.Space.convexZero
        MSS.Variation.reportGrid MSS.Variation.zeroVariation MSS.Variation.fourCurve
        MSS.Variation.proposition2 MSS.Variation.proposition2Free MSS.Variation.twoOnHalfLine
        MSS.Variation.allGrid MSS.Variation.freeGrid MSS.Variation.sharedGrid MSS.Variation.averages
        MSS.Variation.identicalBudgets MSS.Variation.Repeated.minimum MSS.Variation.Repeated.forceTurns
        MSS.Variation.Repeated.Goods.rawMinimum MSS.Variation.Repeated.forceRaw
        MSS.Incidence.oddCount MSS.Incidence.evenCount MSS.Incidence.coding
        MSS.Incidence.evenTradeCount MSS.Incidence.oddTradeCount MSS.Incidence.sixRows
        MSS.Interval.endpoint_iff MSS.Interval.positiveOptimum MSS.Interval.Survey.compressedOptimum
        MSS.Interval.retentionBisection MSS.Binary.transfer MSS.Binary.two MSS.Binary.fixedMin
        MSS.Binary.lower8 MSS.Binary.exclude8 MSS.Binary.exactEight MSS.Binary.exactFour
        MSS.Binary.exactFixed MSS.Binary.strictNull MSS.Binary.strictPattern MSS.Binary.threshold_exists
        MSS.Binary.direct_iff MSS.Binary.directTable MSS.Binary.directFour MSS.Binary.predict_iff
        MSS.Binary.appendixG3 MSS.Binary.appendixG8 MSS.Binary.treeFloor MSS.Binary.finiteListFloor
        MSS.Volume.binaryShare MSS.Volume.proposition6 MSS.Volume.bestCoverage MSS.Volume.table4
        MSS.Volume.fullCorollary2 MSS.Volume.robustVolume MSS.Volume.corollary2 MSS.Volume.denominator
        MSS.Volume.corollary1 MSS.Volume.rawCorollary2 MSS.Volume.rawProposition6
        MSS.retention_iff MSS.fourth_iff MSS.cutoff MSS.Posted.binary_iff MSS.Space.finiteMenu
        MSS.Posted.upper MSS.Posted.optimal MSS.Posted.table MSS.Posted.simplex MSS.Posted.integratedShare
        MSS.Posted.slice MSS.Posted.robustShare MSS.Posted.detected
    """,
    'singleton': """
        MSS.Singleton.rawPointwise MSS.Singleton.lowDimension MSS.Singleton.realBudgets
        MSS.Singleton.subfieldBudgets MSS.Singleton.fixedNegative
        MSS.ThreeEdges.unconditional MSS.ThreeEdges.fromLines MSS.ThreeEdges.atMostThree
        MSS.Singleton.pathRealMinimum MSS.Singleton.pathSubfieldMinimum MSS.Singleton.realMinimum
        MSS.Singleton.subfieldMinimum MSS.Singleton.physicalBox MSS.Singleton.physicalMinimum
        MSS.Singleton.physicalFixedLower MSS.Singleton.physicalEmpty MSS.Singleton.completion
        MSS.Singleton.fixedCompletion MSS.Singleton.gapMaximum MSS.Singleton.sharpOpen
        MSS.Five.sixExact MSS.Five.fiveRaw MSS.Five.singletonFree MSS.Cycles.linearLosses
        MSS.Tables.Conflict.essential MSS.Tables.Nine.minima MSS.Tables.Six.minima
        Kodd.OrderedReport.fixed_lower Kodd.OrderedReport.path_common_lower
        Kodd.OrderedReport.path_critical_common_escape Kodd.OrderedReport.ordered_normal_form_exists
        Kodd.complete_projection_saturation Kodd.OpenDesign.common_open_attainment
        Kodd.OpenDesign.fixed_open_attainment MSS.Critical.firstZero MSS.Critical.stop
    """,
    'bridge': """
        MSS.Link.Numbering.classified MSS.Link.Numbering.familyCount MSS.Link.Numbering.recover
        MSS.Link.openSharp MSS.Link.openEmpty MSS.Link.universalBox
        MSS.Link.threeRaw MSS.Link.commonLower MSS.Link.fixedLower MSS.Link.independentLower
        MSS.Link.independentGrids MSS.Link.fixedGrids MSS.Link.commonGrids MSS.Link.independentHigher
        MSS.Link.assignments MSS.Link.records MSS.Link.Tracks.grid MSS.Link.Tracks.fixed
        MSS.Link.Tracks.common MSS.Link.Tracks.free MSS.Link.Tracks.utility MSS.Link.rawMatrix
        MSS.Link.toArcs MSS.Link.Arcs.orders MSS.Link.Arcs.size MSS.Link.Arcs.projected
        MSS.Link.theorem2 MSS.Link.minimum MSS.Link.empty MSS.Link.openMinimum
        MSS.Link.sharpDiscrepancy MSS.Link.independentSix MSS.Link.independentOne
        MSS.Link.cycleTest MSS.Link.independentTwo MSS.Link.balancedZero
    """,
}


def verify(root):
    sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--published', action='store_true', help='Check archived sources and evidence only')
    archived = parser.parse_args().published
    d = root / ('evidence' if archived else '_build')
    m = json.loads((d/'build_manifest.json').read_text('utf8'))
    project = root.name
    terminal = AUDIT[project]
    check(m['schema'] == SCHEMA and m['project'] == project, 'Wrong manifest')
    check(m['lean_version'].startswith(VERSION) and m['toolchain'] == TOOLCHAIN ==
          (root/'lean-toolchain').read_text('utf-8-sig').strip(), 'Unexpected compiler version')
    modules = m['modules']
    order, imports, external = closure(root, [terminal])
    sources = {'.'.join(f.relative_to(root).with_suffix('').parts) for f in root.rglob('*.lean')}
    check(sources == set(order) == set(modules), f'{project}: source or import closure mismatch')
    parents = parent_entries(root, external, d.name, m['lean_version'])
    check(m['parent_modules'] == parents, 'Parent module manifest mismatch')
    if archived:
        check({p.stem for p in (d/'logs').glob('*.log')} <= sources, 'Unexpected archived logs')

    names, logs, audit, used = {}, [], '', set()
    for name in order:
        entry, src = modules[name], source(root, name)
        check(sha(src) == entry['source_sha256'], name+' source hash mismatch')
        code = src.read_text('utf-8-sig')
        check(not BANNED.search(code), name+' contains a prohibited proof token')
        deps = {x: (parents if x in external else modules)[x]['olean_sha256'] for x in imports[name]}
        check(deps == entry['dependencies'], name+' dependency mismatch')
        check(command(root, root/'_build', name) == entry['command'], name+' command mismatch')
        if not archived:
            check(sha(obj(d, name)) == entry['olean_sha256'], name+' object mismatch')
        file = d/'logs'/(name+'.log')
        if archived and not file.exists() and entry['log_sha256'] == EMPTY_HASH:
            log = ''
        else:
            check(sha(file) == entry['log_sha256'], name+' log hash mismatch')
            log = file.read_text('utf8')
        check(entry['warnings'] == 0 and not re.search(r'sorryAx|(?:warning|error)(?:\([^)]*\))?:', log),
              name+' compiler diagnostic or unexpected axiom')
        if name == terminal:
            check(not re.search(r'^(?:theorem|lemma|def|instance|example)\b', code, re.M),
                  name+' must contain only an audit')
            audit = log
        queries = re.findall(r'^#print axioms ([\w.]+)', code, re.M)
        checks = re.findall(r'^#check ([\w.]+)', code, re.M)
        check(Counter(checks) == Counter(queries), name+' unpaired type or axiom request')
        reports = PRINTED.findall(log)
        check(len(queries) == len(reports), name+' axiom output count mismatch')
        for query, (decl, axioms) in zip(queries, reports):
            check(decl == query or decl.endswith('.'+query), name+' declaration mismatch for '+query)
            check(re.search('^'+re.escape(decl)+r'(?=\s|\.\{)', log, re.M), decl+' missing type')
            ax = {a.strip() for a in axioms.split(',') if a.strip()}
            check(ax <= ALLOWED, decl+' unexpected axiom list '+axioms)
            check(decl not in names, decl+' duplicate public audit')
            used.update(ax)
            names[decl] = name
        if reports:
            logs.append('## '+name+'\n'+log.strip()+'\n')

    missing = set(REQUIRED[project].split()) - names.keys()
    check(not missing, f'{project}: missing core declarations {sorted(missing)}')
    parts = audit.split('BEGIN EXPLICIT TYPES\n')
    check(len(parts) == 2 and parts[0].startswith('BEGIN DEFINITIONS\n'), 'Missing definitions or explicit types')
    definitions = parts[0].split('\n', 1)[1]
    pieces = parts[1].split('END EXPLICIT TYPES\n')
    check(len(pieces) == 2, 'Missing end of explicit types')
    expanded, scan = pieces
    headers = re.findall(r'^Signature (\S+)$', expanded, re.M)
    instructions = source(root, terminal).read_text('utf-8-sig')
    expected = re.findall(r'``([\w.]+)', instructions)
    check(headers and headers == expected and set(headers) <= names.keys(),
          f'{project}: invalid explicit type reports')
    check('⋯' not in expanded and '…' not in expanded, 'Truncated explicit types')
    keys = re.findall(r'^#print ([\w.]+)$', instructions, re.M)
    check(keys and all(k in definitions for k in keys), 'Incomplete definitions')
    counts = SCANNED.findall(scan)
    check({x for x, _ in counts} == sources-{terminal} and len(counts) == len(sources)-1,
          f'{project}: incomplete Lean axiom scan')
    total = sum(int(n) for _, n in counts)
    check(audit.strip().endswith(f'Axiom scan passed for {total} theorem constants in {len(counts)} modules'),
          'Missing final Lean axiom scan')
    logfile = d/'replay.log'
    check(m.get('replay') == dict(replay_spec(root, m), log_sha256=sha(logfile)),
          'Kernel replay input or output mismatch')
    output = logfile.read_text('utf8')
    check(output.startswith(f'Loaded {len(sources)+len(parents)} local modules.'),
          'Kernel replay module count mismatch')
    info = re.search(r'^Lean kernel replay passed\. Distinct theorem names: (\d+)\. '
                     r'Occurrences: (\d+)\. Repeats: (\d+)\. Alternate proofs checked: (\d+)\.$',
                     output, re.M)
    check(info and output.strip().endswith('No theorem excluded.'), 'Incomplete kernel replay')
    distinct, occurrences, repeats, variants = map(int, info.groups())
    additional = 0
    for parent in {e['project'] for e in parents.values()}:
        expected_modules = {n for n, e in parents.items() if e['project'] == parent}
        logpath = root.parent/parent/d.name/'logs'/(AUDIT[parent]+'.log')
        tally = dict(SCANNED.findall(logpath.read_text('utf8')))
        check(expected_modules <= tally.keys(), 'Missing parent theorem counts')
        additional += sum(int(tally[n]) for n in expected_modules)
    check(occurrences == total + additional and distinct + repeats == occurrences
          and output.count('Repeated theorem name: ') == repeats
          and output.count('Rechecking an alternate proof of ') == variants
          and variants <= repeats, 'Kernel replay theorem count mismatch')
    types = '\n'.join(logs)
    if project == 'singleton':
        for decl in ('MSS.Singleton.pathRealMinimum', 'MSS.Singleton.pathSubfieldMinimum',
                     'MSS.ThreeEdges.unconditional'):
            check(decl+': project proof dependency checks passed' in types, decl+' missing dependency audit')
    index = ''.join(f'{decl}\t{names[decl]}\n' for decl in sorted(names))
    summary = (f"{m['lean_version']}\n"
               f"{project}: {len(sources)} local modules, {len(parents)} imported parent modules, "
               f"{len(names)} distinct type and axiom reports, 0 warnings.\n"
               f"{len(keys)} printed definitions, {len(headers)} fully explicit types.\n"
               f"Lean checked {total} theorem constants in {len(counts)} local modules "
               f"(private and generated theorems included). The last module runs the audit.\n"
               f"Kernel replay checked {distinct} theorem names across this import closure "
               f"({occurrences} occurrences, including {additional} parent occurrences).\n"
               f"Union of reported axioms: {', '.join(sorted(used))}.\n")
    for path, data in [('types.txt', types), ('declarations.tsv', index), ('verification.txt', summary),
                       ('definitions.txt', definitions), ('explicit-types.txt', expanded)]:
        if archived:
            check((d/path).read_text('utf8') == data, f'{project}: inconsistent archived {path}')
        else:
            put(d/path, data)
    print(summary, end='')
    print('Published source and evidence hashes checked without running Lean.' if archived else
          'Local sources, objects, import closure and compiler logs checked.')
