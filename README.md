[Finite Measurement of Loss Differences and Curvature](jmp/README.md) · [Revised theorem concordance](jmp/THEOREM_MAP.md)

# What can compensation questions reveal about loss curvature?

Research materials by **Yushang Cheng**.

[Theorem concordance](THEOREM_MAP.md) · [Lean proofs](formalization/README.md) · [Singleton reports](singleton/README.md) · [Common report interface](bridge/README.md) · [Replication](replication/README.md)

The examples use constructed reports. No participant data were collected. The SHA-256 digest below identifies the English manuscript `Manuscript.tex` in UTF-8 with LF line endings.

```text
b8fb8621caf3c9955ac62497921777aca513524c0eb854039e055e6886828e15
```

## Reproduction

Use Python 3.10 or later, Lean 4.33.1 and a built mathlib v4.33.1 checkout. The [environment record](ENVIRONMENT.md) lists versions and dependency revisions. From the repository root, supply the path to the mathlib checkout.

```sh
python build.py --mathlib "/path/to/mathlib4" --force
```

The driver compiles the three projects, replays their declarations in the Lean kernel, verifies the resulting files and runs the exact-rational examples. It writes local products under each project's `_build/` directory. It reads mathlib without changing it. Use `--lean "/path/to/lean"` to select an executable, or set `LEAN` and `MATHLIB_DIR`. Subsequent builds can omit `--force` to reuse checked local objects.

| Command | What it checks |
|---|---|
| `python build.py --published` | Archived source digests, import closures, Lean logs, types, axiom reports and replay records, followed by the replication examples. Requires only Python. |
| `python build.py --verify-only` | Existing local objects and logs, followed by replication. Run after a local build. |
| `python build.py --replication-only` | Exact comparisons of the four scripts with their expected output. |
| `python build.py --mathlib "/path/to/mathlib4" --force --lean-only` | A complete Lean build, kernel replay and evidence check. |

The [five manuscript figures](replication/README.md#figures) have standalone XeLaTeX sources. Four supplementary Lean calculations for Figure 4 have [separate types and axiom reports](replication/FigureProfiles.txt).

## Reading the evidence

The [concordance](THEOREM_MAP.md) gives statement numbers, Lean declarations and hypotheses. The main project treats additive and submodular gains, losses on the half-line, fixed questionnaires, interval data, binary decisions and volumes. The singleton project treats observed orders, completion and the critical query budgets. The bridge identifies the two report formats, including tied thresholds and initial signs.

The [declaration index](evidence/index.tsv) gives source and output line numbers for 557 declarations. The compiler logs contain their types and `#print axioms` output. The 78 expanded signatures include all declarations whose short output elides proof arguments. The last module of each project checks every local theorem, including private and generated theorems. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](Replay.lean) also checks alternative proofs of equation lemmas generated in different files.

| Project | Verification | Types and axioms | Explicit signatures | Definitions | Replay |
|---|---|---|---|---|---|
| Main | [Report](formalization/evidence/verification.txt) | [Types](formalization/evidence/types.txt) | [Signatures](formalization/evidence/explicit-types.txt) | [Definitions](formalization/evidence/definitions.txt) | [Log](formalization/evidence/replay.log) |
| Singleton | [Report](singleton/evidence/verification.txt) | [Types](singleton/evidence/types.txt) | [Signatures](singleton/evidence/explicit-types.txt) | [Definitions](singleton/evidence/definitions.txt) | [Log](singleton/evidence/replay.log) |
| Bridge | [Report](bridge/evidence/verification.txt) | [Types](bridge/evidence/types.txt) | [Signatures](bridge/evidence/explicit-types.txt) | [Definitions](bridge/evidence/definitions.txt) | [Log](bridge/evidence/replay.log) |

The [full build log](evidence/build.log) records compiler invocations by module and the replication comparisons. [The environment record](ENVIRONMENT.md) explains the counting conventions and the role of the archived files.

The [license](LICENSE) covers the original repository materials. See [third-party notices](THIRD_PARTY.md) for dependencies. Correspondence and permission requests may be sent to Yushang Cheng at 1302573502@qq.com.
