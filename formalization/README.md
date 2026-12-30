# Gains, losses and experimental design

[Theorem concordance](../THEOREM_MAP.md) · [Environment](../ENVIRONMENT.md)

## Reading the model

[Report](MSSReport.lean) records one positive answer for each distinct payment-good and gift-set pair. Its ordered node list contains every distinct threshold in the corresponding payment group. [Support](MSSSmall.lean) counts physical questions. [Report uniqueness](MSSUniversalOpen.lean) shows that the ordered representation is determined by the answers, including ties.

[Gain](MSSGain.lean) imposes positive marginal gains, diminishing returns and the retention bound. [Additive preferences](MSSPreferences.lean) recover the single vector of unit gains at retention one. A loss is anchored at zero, continuous, strictly increasing and unbounded on the positive half-line. [The finite test](MSSReport.lean) uses one valuation across all groups. The multiplier on a loss is 1 for convexity, −1 for concavity and 0 for an unrestricted direction.

The first comparison for the shape test uses two loss secants. [Section 4](MSSSignGrid.lean) instead starts from the payment good's unit gain. [Sign assignment](MSSAssigned.lean) counts switches in compatible labels and fixes the first label even when the first difference vanishes. [Variation](MSSVariationValues.lean) takes a supremum over all finite grids, allowing infinite values. [Repeated gains](MSSVariationMinimum.lean) identify the minimum on the payment axis as well as the minimum across complete utilities.

## Main entry points

| Question | Source |
|---|---|
| How can one loss curve implement the observed answers? | [Interpolation](MSSInterp.lean), [additive implementation](MSSPreferences.lean), [multilinear extension](MSSMultilinear.lean) |
| What do singleton trades identify? | [Geometric gains](MSSGeometric.lean), [unit comparison](MSSUnitUtility.lean), [one-sided derivatives](MSSKink.lean) |
| What is the least cost on a fixed support? | [Raw reports](MSSDesignCases.lean), [boxes](MSSOpenCosts.lean), [general open sets](MSSUniversalOpen.lean) |
| Which spacing rules and gain ratios are sharp? | [Ordered bundles](MSSBundleReport.lean), [four thresholds](MSSRawFour.lean), [normalized capacities](MSSPairRatios.lean) |
| What changes with intervals and posted prices? | [Intersection](MSSIntervalRows.lean), [positive optimum](MSSEndpointLP.lean), [bisection](MSSBisection.lean), [direct utility comparisons](MSSDirectVotes.lean), [trees](MSSTree.lean) |
| How are the regions measured? | [Threshold volumes](MSSRawVolume.lean), [prices and shares](MSSFigures.lean) |
| What is counted in Appendix H? | [Labelled incidences](MSSGraphLabels.lean), [map from critical reports](../bridge/MSSIncidenceLink.lean) |

The build target [MSSAuditAll](MSSAuditAll.lean) imports the terminal modules. The [verifier](../lean_verify.py) checks that this import closure includes every Lean source in the directory.

## Checking this project

Use the [root build](../README.md#reproduction) for all three projects. From this directory, the following commands compile the project and check its local outputs.

```sh
python build.py --mathlib "/path/to/mathlib4" --force
python verify.py
```

Run `python verify.py --published` to inspect the archive with Python. [Declaration index](evidence/declarations.tsv) · [Types and axioms](evidence/types.txt) · [Explicit types](evidence/explicit-types.txt) · [Definitions](evidence/definitions.txt) · [Kernel replay](evidence/replay.log) · [Verification](evidence/verification.txt)
