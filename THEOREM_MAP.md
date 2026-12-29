# Manuscript-to-artifact concordance

The [README](README.md) identifies the LaTeX source by its SHA-256 digest. Section and result numbers below refer to that source. Lean statements concern real thresholds unless noted. The theorem name alone does not extend a proof to related claims. The archived declarations and actual types are in [types.txt](formalization/evidence/types.txt).

## Formal scope

| Location | Selected Lean declarations | Scope |
|---|---|---|
| Section 2, Lemma 1, Appendix D.1 | `MSS.PL.Report`, `FiniteFit`, `shared`, `full`, `goodSpecific`, `support` | One positive threshold per distinct trade, a nonempty gift set excluding the payment good, shared heights at ties, strict height increases between knots and a common valuation across rows. Tied questions count separately. The implementation constructs full-domain utility. |
| Theorem 1 and Proposition 1 | `MSS.Space.singleBoth`, `MSS.Unit.reportIdentification`, `incomparable`, `additive`, `quotientPath` | Convex and concave singleton fits can use different gains. The augmented graph gives both strict comparison directions and the equality criterion. The three-question minimality argument and the derivative discussion are in the paper. |
| Proposition 2 and Appendix C | `MSS.Variation.averages`, `exactTurns`, `identicalBudgets` | The Lean results concern loss-only secants. The prescribed first sign, gain anchor, average inequalities and terminal extension in Proposition 2 are additional analytical arguments. |
| Theorem 2, Table 1, Appendices E, F and H | `MSS.gap_inverse` | Arithmetic inversion for positive discrepancies in (E.2), conditional on the budget formulas. The completion identity, six-question theorem, cycle criterion, construction, general lower bounds and open attainment are proved in the manuscript. |
| Proposition 3 and Appendix A | `MSS.BundleCone.convexCriterion`, `convexObstruction`, `concaveCriterion`, `generated_obstruction` | Convex criterion on finite slope lists. The abstract concavity criterion assumes finite generation, nonnegative rays and positive base increments. The paper specializes it to the polyhedral gain cone. |
| Theorem 3 and the counts in Theorem 5 | `MSS.Space.noSingle`, `MSS.PL.twoSaturation`, `fixedGoods`, `exactFour`, `MSS.Three.exactBehavior`, `openEight` | Exact thresholds. One common direction when specified, independent directions with shared gains otherwise. The three-good proof uses all nine possible slots. The eight-question construction admits a common witness over an open box. |
| Proposition 4, Theorems 4 and 5 | `MSS.four`, `forced_peak`, `additive_iff`, `MSS.Space.zeroSaturation`, `endogenous` | Shape tests for ordered exact reports under a common lower bound, the forced peak and the zero-bound saturation result. The local ratio and prediction are covered below. |
| Proposition 5, Appendix C | `MSS.Variation.averages`, `coarse`, `identicalBudgets`, `MSS.Variation.Repeated.menuMinimum` | Block averages, variation with zero differences removed, and the repeated-gain construction at the menu interface. No gain anchor in these variation statements. |
| Corollary 1, Appendix D.2 | `MSS.joint`, `sam`, `MSS.Interval.endpoint_iff`, `independent`, `downward` | Closed intervals, the worst corner and the tolerance test. General intervals use a sorted grid with endpoint coverage and a common realized threshold for repetitions. |
| Theorem 4 and (14) | `MSS.retention_iff`, `MSS.fourth_iff`, `MSS.cutoff` | At positive gaps, one shared valuation satisfies the four concave secants and the exact marginal equation iff the ratio is positive, at most one, at least the floor, and strictly below q/a. The fourth-gap criterion covers both directions. The cutoff also treats d ≤ c. |
| Corollary 2 | `MSS.Posted.simplex`, `slice`, `robustShare` | Equivalence of the box inequalities and transformed simplex constraints, then evaluation of the normalized slice integral with truncation. The Jacobian, null boundaries and four-dimensional measure reduction are analytical. |
| Theorem 6 | `MSS.Posted.binary_iff`, `detected`, `MSS.Space.finiteMenu` | Increasing positive prices. Shared gain and four strictly increasing loss heights with monotone secants in either direction. Weak choices at ties. The rejection equivalence covers all answer vectors without an order prior. Away from ties the detected rectangle inequalities follow. For any finite list, all patterns admitting consistent exact completions have concave completions for every sufficiently small common positive floor. The strict-witness refinements, general binary minima and Appendix G remain analytical. |
| Proposition 6 and Table 4 | `MSS.Posted.integratedShare`, `upper`, `optimal`, `table` | Normalized one-dimensional integral, bound for all feasible real prices, attainment and exact ratios. Reduction from the four-dimensional ordered region to its slices is analytical. |

## Analytical results and exact-rational replication

The following checks illustrate the paper’s arguments. The preceding table specifies the exact scope of each Lean proof.

| Location | Analytical content | Replication files |
|---|---|---|
| Proposition 2 and Appendix F | Anchored all-grid condition and alternating products on cycles | `design_checks.py` checks both tail directions and two cycle examples. `construction_checks.py` checks shared sources. |
| Theorem 2, Appendices E and H | Completion and sharp counts | `finite_checks.py` checks the two tables, attainment examples, inversion and labeled incidences. `construction_checks.py` checks selected updates. Its output key E denotes the critical cases used to prove (E.1) in Appendix H. |
| Theorem 4, Section 6.2 | Local retention and prediction | `design_checks.py` checks pairwise interaction witnesses, the open endpoint at one half and the prices in Sam's example. |
| Corollary 2 | Volume of the ordered rejection region with common error | `design_checks.py` constructs vertices using the original threshold coordinates and evaluates simplex determinants. |
| Theorem 6 and Appendix G | Binary minima, the unique pattern at increasing prices, and the absence of a single finite price list for all positive bounds | `design_checks.py` constructs strict fits for the other fifteen patterns, checks necessary slope inequalities and witnesses for the target pattern, and checks the three- and eight-offer examples. The finite-list argument uses exact completions as specified above. |
| Proposition 6 and Table 4 | Optimal increasing prices on the given menu | `design_checks.py` enumerates two price grids containing the analytic optimizers. The continuous inequality and its attainment are proved in MSSPrice.lean. |

For the commands and outputs see [replication](replication/README.md) and [Lean](formalization/README.md). Finite examples check the implementation and numerical illustrations. They do not prove the general theorems.
