# Finite Measurement of Loss Differences and Curvature

**Yushang Cheng**  
Supplementary material S1 · Lean proofs and replication materials

Start with the [concordance for this article](THEOREM_MAP.md). Its links give the Lean types and axiom reports for the numbered results. The examples use constructed reports throughout. There are no participant data.

English manuscript SHA-256 (UTF-8 with LF line endings)

    ff29af4b95839ab2d8286bed5dd8e097bb1080fb556a253eb89b0b6846f0edc3

[Consequences of the measurement results](measurement/JConsequences.lean) proves the marginal decomposition, the necessary relative scale, unboundedness below full retention, uniform convergence under a fixed cap greater than one, exclusion at the unit cap and the ranking reversal after refusal.

## Contents

- [Measurement](measurement/) contains ten Lean modules for the four offers, normalized loss differences and the fifth question. [Audit.lean](measurement/Audit.lean) prints 27 theorem types, their axiom dependencies and the predicates used in the statements.
- [Replication](replication/) contains the figure sources for this article, exact arithmetic checks for the measurement examples and [expected output](replication/measurement_checks.txt).
- [Baseline](../) preserves the earlier supplement, including the remaining Lean projects, their verification records and the [earlier replication programs](../replication/README.md). The manuscript digest, numbering, figure labels and archive references inside that directory apply to the earlier manuscript only. The files in jmp accompany the present article.
- [SHA256SUMS](SHA256SUMS) lists the digests of the files in this directory except the list itself. See [LICENSE](../LICENSE) and [third-party notices](../THIRD_PARTY.md).

## Checking the supplied results

From a checkout of this repository run the following commands from the directory containing this README. Python 3.10 or later suffices for either command. All Python programs use the standard library.

```sh
python build.py --published
python build.py --replication-only
```

The first command verifies file digests, dependency records, recorded Lean checks and the outputs of all five Python programs. It reads the saved proof records without invoking Lean. The second runs just the examples. The new [measurement program](replication/measurement_checks.py) checks the rational witnesses for binary choices, the retention and relative-value examples, and the two curves in Figure 1. These checks illustrate the results. The proofs for arbitrary real inputs are in Lean.

## Compiling the proofs

Use Lean 4.33.1 and a built mathlib v4.33.1 tree. The [environment record](../ENVIRONMENT.md) identifies the release and explains how to prepare mathlib with Lake. The Python driver sets the Lean import path and writes build products to project-local `_build` directories. Replace the example relative path below with the path to the mathlib checkout.

```sh
python build.py --mathlib ../mathlib4-v4.33.1 --force
```

This rebuilds the three baseline projects, runs their checks, compiles the measurement project and runs the examples. To check only the measurement project and its required baseline modules, use

```sh
python build.py --mathlib ../mathlib4-v4.33.1 --measurement-only --lean-only
```

The driver accepts `--lean` to specify a compiler. It also reads `LEAN` and `MATHLIB_DIR`. Optional `--cache` with `--measurement-only` selects a directory of previously compiled baseline objects. The driver checks all 73 object digests against [deps.json](measurement/deps.json) before using that option. Omit it for a fresh build from the supplied sources.

## Verification record

The [measurement build](measurement/evidence/build.log) used the 73 baseline dependencies checked by digest, compiled all ten proof modules and the audit file, and compared the audit output with the recorded types and axioms. The [audit](measurement/evidence/Audit.log) reports only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](measurement/evidence/replay.log) covered these 84 local modules together. It excluded no theorem. Counts in the replay include imported local and compiler-generated declarations. The [baseline verification record](../evidence/build.log) documents the earlier builds separately.

## Reproducing the figures

In [replication](replication/), compile each of `Figure_1.tex`, `Figure_2.tex`, `Figure_3.tex`, `Figure_4.tex`, `Figure_A1.tex`, `Figure_E1.tex` and `Graphical_Abstract.tex` with XeLaTeX. Keep `Proof_map.tikz` beside `Figure_A1.tex`. For example,

```sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error Figure_1.tex
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error Figure_A1.tex
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error Graphical_Abstract.tex
pdftoppm -singlefile -r 600 -tiff -tiffcompression lzw Graphical_Abstract.pdf Graphical_Abstract
```

The optional last step uses Poppler to produce the graphical abstract as a TIFF. Figure E.1 is the completion example formerly numbered Figure 1.
