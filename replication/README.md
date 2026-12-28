# Replication

Run from this directory using Python 3.10 or newer and the standard library.

~~~sh
python finite_checks.py
python construction_checks.py
~~~

Compare the results with the files in [expected](expected/). The scripts run exact rational checks on selected examples, structural cases, and threshold perturbations. The construction checks require assertions, so run Python without the optimization flag `-O`.

The solver assumes positive additive item gains. Raw records are distinct pairs of payment good and nonempty gift set. Equal thresholds share a knot and impose exact equalities on summed gains. Different thresholds impose strict increase. The solver recognizes the following tests.

| Mode | Comparison used |
|---|---|
| `loss` | Within-loss secant slope differences. Each payment good chooses its direction separately. Cap zero expresses the paper's good-specific convex-or-concave null. |
| `convex`, `concave` | Within-loss secant slope differences with the indicated direction on every payment good. |
| `plus`, `minus`, `common` | The first difference compares the unit gain with the first secant slope. The initial sign is fixed or common across payment goods. |
| `free` | Gain-to-first-secant difference included, with initial directions chosen separately. |

The four-question bundle design uses thresholds (2, 3, 4, 6) and the eight-question design uses three goods. The solver checks both designs at the reported thresholds and at the corners with coordinate perturbations ±1/100. The second script checks selected submodular gain witnesses and the interval tolerance formula.

Compile `Figure_1.tex` and `Figure_2.tex` with XeLaTeX to render the standalone figures.
