# Replication

Use Python 3.10 or newer with the standard library. Run `python build.py --replication-only` from the repository root to compare all three outputs with their archived values. To run the scripts separately, use the following commands in this directory with assertions enabled.

~~~sh
python finite_checks.py
python construction_checks.py
python design_checks.py
~~~

The outputs should match the corresponding files in [expected](expected/). The calculations use exact rational arithmetic. They check finite instances of the analytic arguments. For the formal results see the [theorem map](../THEOREM_MAP.md).

## What the scripts check

- `finite_checks.py` uses one strictly positive gain per item for the exact additive reports. It checks the completion and six-question examples, budget inversion, graph counts, and the four- and eight-question designs, including all corners of coordinate perturbations of size 1/100.
- `construction_checks.py` checks selected critical reductions (Appendices E and H), the two-row construction in Appendix F, submodular witnesses, geometric spacing, Figures 1 and 2, and the reporting tolerance.
- `design_checks.py` imports the homogeneous Fourier–Motzkin solver from `finite_checks.py`. It checks the terminal-slope example, two cycle examples, local retention bounds, the four posted offers and Appendix G. It computes volumes directly from intersections in threshold coordinates, including degenerate cases. The final two searches use integer prices below 16 and 44. These grids contain the optimizers in Table 4. The claim for all real prices follows from the paper's inequality.

For a prescribed start, the first assigned sign applies even when the first difference is zero. The helper `switches` returns `None` when the first nonzero slope change occurs at the first difference and contradicts that assignment. A regression test compares this helper with direct sign assignments in 242 short cases. The separate function `minimum` returns `None` if no fit is found within the searched range.

The binary checks permit either choice at indifference. The alternative patterns use strict additive witnesses. Ordered thresholds are imposed for the coverage calculation only. The reported percentages divide the binary share by the exact share of the same ordered region.

## Exact report conventions

Each exact report consists of distinct payment-good and nonempty gift-set pairs. Equal thresholds at a given payment good share a knot and impose exact height equalities. Different thresholds impose strict ordering. Each trade counts. The solver uses the following modes.

| Mode | Comparison |
|---|---|
| `loss` | Differences between consecutive loss slopes. Each good chooses a direction. Zero turns expresses the main null. |
| `convex`, `concave` | Loss slopes with the specified direction on all goods. |
| `plus`, `minus`, `common` | Observed grids with the unit gain prepended. The first assigned sign is fixed or common across goods. |
| `free` | The unit gain is prepended and the observed first signs are independent. |

Use XeLaTeX to render `Figure_1.tex` and `Figure_2.tex` independently. The same TikZ drawings are embedded in the manuscript.
