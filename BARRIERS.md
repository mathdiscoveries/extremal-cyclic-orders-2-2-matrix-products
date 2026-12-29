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

## Earlier results and extensions

- **Tours and reliability (rows 1–5).** Supnick's shortest tour for symmetric
  Monge costs gives the C+ comparison after a change of sign. We know the
  statement through Çela, Deineko and Woeginger (Theorem 2.1) and Liang
  (Theorem 3.1). We did not consult Supnick's original. The proof here uses
  segment reversals. Du and Hwang's consecutive-2-out-of-n reliability
  result (1986, abstract only) gives the C− order for independent items,
  with M = [[1,1],[1,0]] and D_i = diag(p_i,1−p_i), 0 < p_i < 1, ranked
  by (1−p_i)/p_i. The matrix result treats a general nonnegative M and
  distinguishes both signs of its determinant and the zero case.
- **Four factors and rates (rows 6–7 and 13–14).** Laskawiec
  (arXiv:2406.16680v2, Theorem 2.2) gives
  tr(ABAB) − tr(AABB) = −det(AB−BA) for real 2 by 2 matrices.
  Row 6 evaluates this identity directly for A and B obtained by scaling
  the rows of M. The proof of Corollary 5.4 gives the strict mixed-product
  comparison for two real diagonalizable matrices with det(AB−BA) > 0
  when both traces are nonzero. We add this trace condition for the
  repeated-singular-value issue described in the README. Row 14 independently
  proves `rate(w) ≤ m(μ)` for any valid family with `det M > 0` and any
  nonempty word `w` over a finite alphabet of its letters with prescribed
  positive rational frequencies `μ` summing to one. The inequality is
  strict exactly when two letters of `w` have different ratios `t/s`.
  Row 13 gives the full interval of rate limits for negative determinant.
- **Halvings (row 15).** Tyler B. Hughes (2026, DOI 10.5281/zenodo.25338131)
  obtained 2^S > 3^L for a = 2, b = c = 1. The proof here uses the
  one-letter rates at adjacent integer halving counts. It strengthens
  that bound and treats all integers a, b ≥ 1 with a + b odd. Sharpness
  is over all positive odd offsets c together.

These comparisons supply context. None is an external premise of the
formal statements.

## Outside the compared statements

- Only the maximum over cyclic orders is treated. Nothing is stated about the minimum.
- The matrices in the cyclic products are 2 by 2. The lap systems can have larger coefficient matrices.
- A word is called realizable if it occurs for some positive odd multiple `N` of the base offsets.
  The spectral criterion decides existence for some positive odd `N`. It does not classify words for a
  prescribed `N`.
- For `det M > 0` Lean proves that `m(μ)` is the largest limit of the rates. It does not determine the whole set of
  limits in that case.
- Some steps of the written proof are replaced by other arguments. `sources/lean-proof.md` lists them.
