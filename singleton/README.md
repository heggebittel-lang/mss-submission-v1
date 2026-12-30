# Singleton reports

The [theorem concordance](../THEOREM_MAP.md) lists the entry points for completion, observed-order budgets and independent starts. [The bridge](../bridge/README.md) states these results on the report type used for bundle questions.

## Reports and orders

[OrderedReport](Kodd/OrderedReport.lean) gives a knot one strictly positive threshold and a nonempty set of sources. A source belongs to at most one knot in its payment row. The row's query count is the sum of source-set sizes. Equal thresholds force exactly equal gains. [OrderedSupport](Kodd/OrderedSupport.lean) normalizes a threshold vector on an injectively labelled set of trades.

The signs in [Sign](Kodd/Sign.lean) allow equality in both directions. A prescribed start fixes the first assigned sign, including a zero first difference. In the budget and completion interfaces `false` selects a fixed positive start and `true` permits a common start of either sign. The latter can change when a lower-order fit is constructed. Independent starts are a separate policy. All rows use one positive gain vector within each fit.

## Appendix E and Appendix H

[Ordered costs](MSSOrderedCosts.lean) gives the pointwise reductions, the low-dimensional infinities and the exact prices over the reals and each subfield of the reals. The fixed negative start has a lower bound. The reductions apply to arbitrary data in a linearly ordered field. For the upper bounds over a real subfield, a rational point is chosen inside a real open box. [Physical supports](MSSPhysical.lean) use one coordinate for each actual ordered pair and one high-order gain vector throughout a box.

| Proof step | Source |
|---|---|
| A common zero-order fit for any three trades | [Linear certificate](MSSFieldThree.lean) and [transfer to knot data](MSSUnconditional.lean) |
| Lower bound and critical classification | [Fixed sign](Kodd/OrderedLower.lean), [normal form](Kodd/OrderedNormalForm.lean), [outside sources and targets](Kodd/OrderedCriticalRoles.lean) |
| Endpoint construction | [Target order](MSSRanked.lean), [endpoints and feedback](MSSEndpoint.lean), [single and double rows](MSSIntegrated.lean) |
| Stop at the first vanishing difference | [Affine path](MSSPath.lean), [preservation of feasibility](MSSStopped.lean) |
| Entry from a legal report, followed by a proof-dependency check | [Common lower bound](MSSIntegrated.lean), [real and subfield minima](MSSRoute.lean) |
| Completion and the sharp drop | [Completion](MSSCompletion.lean), [maximum discrepancy](MSSGap.lean), [failure without local finiteness](MSSStartConflict.lean) |
| Numerical tables | [Six to twelve questions](MSSTableSix.lean), [nine to thirty questions](MSSTableNine.lean) |

[MSSRoute](MSSRoute.lean) checks selected dependencies in the elaborated common-start proofs. These checks require the three-trade construction, normal form, endpoint and stopping argument and exclude dependence on earlier common lower and exact minimum results.

## Appendix F

[The five-question argument](MSSBend.lean), [six-trade attainment](MSSRawSix.lean) and [one-switch saturation](MSSFreeOne.lean) use the same support convention. Gains and ties are shared across payment goods. [The cycle criterion](../bridge/MSSCycleLink.lean) works with the quotient of the observed gains by ties.

The local libraries under `Kodd/` and `JetLegacy/` supply earlier results used by the proofs. The terminal module [MSSSingletonAudit](MSSSingletonAudit.lean) imports the full singleton project.

## Checking this project

Use the [root build](../README.md#reproduction) for all three projects. From this directory, the following commands compile the project and check its local outputs.

```sh
python build.py --mathlib "/path/to/mathlib4" --force
python verify.py
```

Run `python verify.py --published` to inspect the archive with Python. [Declaration index](evidence/declarations.tsv) · [Types and axioms](evidence/types.txt) · [Explicit types](evidence/explicit-types.txt) · [Definitions](evidence/definitions.txt) · [Kernel replay](evidence/replay.log) · [Verification](evidence/verification.txt)
