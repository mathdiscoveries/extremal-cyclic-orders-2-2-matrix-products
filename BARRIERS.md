# Formalization Status (`SignDetDecidesCyclicOrderMaximizesSpectral`)

**Remaining barriers: none. All 16 compared theorems are proved, and none has an external hypothesis.**

The proofs use no `sorry` and no `native_decide`, and only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `extremal_cycles_exist` | proved | `Cycles`, `Main` |
| 2 | `cycle_determines_product` | proved | `PartA`, `Main` |
| 3 | `partA_det_neg` | proved | `PartA`, `Main` |
| 4 | `partA_det_pos` | proved | `PartA`, `Main` |
| 5 | `partA_det_zero` | proved | `PartA`, `Main` |
| 6 | `four_letter_identity` | proved | `PartA`, `Main` |
| 7 | `sign_condition_exact` | proved | `PartA`, `Main` |
| 8 | `coupled_lap_iff_map` | proved | `Laps`, `Main` |
| 9 | `recurrence_lap_iff_cycle` | proved | `Laps`, `Main` |
| 10 | `lap_word_letters` | proved | `Laps`, `Main` |
| 11 | `partB_realizable_iff` | proved | `Laps`, `PartB`, `Main` |
| 12 | `partB_one_ordering` | proved | `PartB`, `Main` |
| 13 | `partC_det_neg` | proved | `PartC`, `Main` |
| 14 | `partC_det_pos` | proved | `PartC`, `Main` |
| 15 | `partD_sharp_floor` | proved | `PartD`, `Main` |
| 16 | `det_sign_extremal_cyclic_orders_and_halving_maps` | proved | `Main` |

## Outside the compared statements

- Only the maximum over cyclic orders is treated. Nothing is stated about the minimum.
- All matrices are 2 by 2.
- A word is called realizable if it occurs for some positive odd multiple `N` of the base offsets. Nothing is
  stated for a prescribed `N`.
- For `det M > 0` Lean proves that `m(μ)` is the largest limit of the rates. It does not determine the whole set of
  limits in that case.
- Some steps of the written proof are replaced by other arguments. `sources/lean-proof.md` lists them.
