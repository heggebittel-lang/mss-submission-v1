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
| `plus`, `minus`, `common` | Gain-to-first-secants differences included. The first assigned sign is fixed or shared across all payment goods. These modes cover the observed-grid diagnostic. |
| `free` | Gain-to-first-secant difference included, with initial directions chosen separately. |
| `side`, `side+`, `side-` | Auxiliary checks with a fixed side of the unit-gain line on every grid. These modes are separate from the paper's main loss-curvature null. |

The two legacy singleton examples are labeled explicitly in the output. The manuscript's four-question example is the bundle design with thresholds `2, 3, 4, 6`. The eight-question example uses three goods. The solver does not optimize over general submodular gains or arbitrary interval reports. The second script verifies particular submodular gain witnesses and the interval tolerance formula.

Compile `Figure_1.tex` and `Figure_2.tex` with XeLaTeX to render the standalone figures.
