# How the Lean proof follows `proof.md`

> This package omits the external script described here.

The statements are those of `target.md`. This file goes through `proof.md` from start to end and names, for
each lemma or separate argument, the library theorem that proves it or takes its place.

- **Proved** means that a Lean theorem states the step.
- **Replaced** means that Lean proves something else, or something weaker, that is enough for the theorems
  of Parts A to D. The last column then says what Lean proves.

All names are in the namespace `SignDetDecidesCyclicOrderMaximizesSpectral`, and the modules are files of the
folder with that name. Matrices are real and 2 by 2. `Ty i X` says that `X` has nonnegative entries, positive
off-diagonal entries and a positive diagonal entry at `i`. In Lean, positions and labels are counted from `0`.

## The main differences

1. **The function `E(p, q)`.** `proof.md` defines it as the supremum of `Φ` over the pair laws with
   marginals `b(p)` and `b(q)`, minus `(η(p) + η(q)) / 2`, and differentiates it. Lean uses the dual
   expression `pot M p q`, the infimum over real `x, y` of
   `ln(α + β e^y + γ e^x + δ e^(x+y)) - p x - q y`, for a matrix `M` with positive entries and `p, q` in the open
   interval `(0, 1)`. The four-point inequality then follows from a pointwise inequality, without
   derivatives. That `pot M p q` equals this supremum, which is `E(p, q) + (η(p) + η(q)) / 2`, is not
   proved in Lean and not used.
2. **Matrices with a zero entry.** Lean does not treat the shapes of the set `Ω` for `α = 0` or `δ = 0`. In
   Part A and for the bound `rate(w) ≤ M(μ)` it takes a limit of positive matrices. The comparison with the
   one-letter rates is proved directly for every matrix with `Ty i`, along eigenvectors.
3. **The average of the one-letter rates.** In place of the maximum over `p`, Lean uses for symmetric `M` the
   identity `(aᵀMb)² - (aᵀMa)(bᵀMb) = -det(M) (a_0 b_1 - a_1 b_0)²` and its analogue for `M D M`.
4. **Long words.** In place of the block lemma with the constant `χ`, Lean collects equal factors and bounds the
   row sums of their powers. In place of the mixed word it exchanges two letters at a time, which changes
   `ln ρ` by at most a constant.
5. **Part D.** Convexity of `r_k` is proved at natural numbers `k`, without a derivative.

## Section 0

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Fact 0.1, `T² - 4Δ ≥ 0` and the formula for `ρ(X)` | Proved | `disc_nonneg`, `specRadius_eq` (`Basic`) | For `X` with nonnegative entries. |
| Fact 0.1, the two real eigenvalues, and the identity for `T² - 4Δ` | Replaced | `mem_spectrum_map_iff` (`Basic`); `specRadius_root`, `trace_le_two_mul` (`Perron`) | The complex eigenvalues of a real `X` are the roots of `z² - T z + Δ`. For nonnegative `X`, `ρ(X)` is a root and `T ≤ 2 ρ(X)`. The identity is used inside the proofs only. |
| Fact 0.1, bounds by the entries | Proved | `specRadius_entry_bounds` (`Supplement`) | For nonnegative `X`: `ρ(X)` is at least each diagonal entry, at least `2c` if all entries are at least `c`, and at most `2c` if all entries are at most `c`. |
| Fact 0.2, Perron vectors | Replaced | `exists_right`, `exists_left` (`Perron`) | For nonnegative `X` with positive off-diagonal entries there are positive right and left eigenvectors with eigenvalue `ρ(X)`. The explicit vectors and `ρ(X) > max(X_11, X_22)` are not stated. |
| Definition 0.3, and `D M_0` has the type of `M_0` | Replaced | `Ty`, `Ty.diagMat_mul` (`Perron`) | `Ty i` asks for one positive diagonal entry and leaves the other one free. It is kept by a positive diagonal factor on the left. |
| Fact 0.4, a product of two matrices of one type | Proved | `Ty.mul_pos` (`Perron`) | If `Ty i X` and `Ty i Y`, all entries of `X Y` are positive. |
| Fact 0.4, longer products, rows and columns | Replaced | `Ty.mul`, `seg_ty`, `Ty.mulVec_pos`, `Ty.vecMul_pos` (`Perron`) | A product of one or more factors with `Ty i` has `Ty i`. A matrix with `Ty i` maps positive column and row vectors to positive ones. |
| Fact 0.5, Gibbs inequality | Replaced | `log_quad` (`OneLetter`), `log_four` (`Potential`) | Concavity of the logarithm for the weights that occur, with a strict case in `log_quad`. |
| Fact 0.6, rearrangement | Replaced | `site_sum_sort` (`PartA`) | The inequality for the sums that occur in Section 5, from Mathlib's rearrangement inequality. |

## Section 1

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Lemma 1.1 | Replaced | `cyclicProduct_conj` (`PartA`), `exists_symmetric` (`Rates`) | Replacing `M` by `diag(1, c) M diag(1, 1/c)`, `c ≠ 0`, does not change the trace of a cyclic product. For nonnegative `M` with positive off-diagonal entries there is a symmetric matrix with the same determinant and the same spectral radius of every cyclic product with positive `s_i, t_i`. The polynomial in `α, δ, βγ` is not stated. If `βγ = 0`, Lean uses a limit. |
| Lemma 1.1, the determinant formula | Replaced | `cyclicProduct_det` (`PartA`) | `det` of the cyclic product is the product over `i` of `det(D_i M)`. |
| Lemma 1.2 (a), rotation and reversal | Proved | `cyclicProduct_rotate`, `cyclicProduct_reverse` (`Supplement`) | For nonnegative `M`, `n ≥ 1` and positive `s_i, t_i`, which may repeat: trace and spectral radius do not change under rotation by one place, nor under reversal. |
| Lemma 1.2 (a), dependence on the Hamiltonian cycle only | Proved | `cycle_determines` (`PartA`) | For nonnegative `M`, `n ≥ 3` and positive `s_i, t_i`. The proof does not show that two arrangements with the same neighbours differ by a rotation or reversal. It compares sums over neighbours (`cycSum_congr` in `Cycles`). |
| Lemma 1.2 (b) | Proved | `specRadius_le_iff`, `specRadius_lt` (`Perron`), `cyclicProduct_det` (`PartA`) | For nonnegative matrices with equal determinants, `ρ(X) ≤ ρ(Y)` if and only if `tr X ≤ tr Y`. `trace_and_radius_le` applies this to two arrangements. |

## Section 2

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Definitions of `Φ`, `E`, `ε`, `U_D` | Replaced | `pot0`, `pot`, `site`, `avg` (`Potential`) | See difference 1. `site s t p` is `U_D(p) - η(p)`. |
| `E(p, q) = E(q, p)` | Replaced | `pot_symm` (`Potential`) | The same for `pot` and symmetric `M`. |
| Proposition 2.1, the vectors `u_k` | Replaced | `exists_chain` (`Perron`) | Positive column vectors with `u_k = A_k u_{k+1}` and positive row vectors with `l_{k+1} = l_k A_k`, for `n ≥ 1` factors with `Ty i`. The factor `ρ` appears when the cycle closes. |
| Proposition 2.1 (a), with (2.1) | Replaced | `pot_step_le`, `value_le_log` (`Potential`) | For `M` with positive entries, `n ≥ 1`, positive `s_k, t_k` and `p_k` in `(0, 1)`: the value at `p` is at most `ln ρ`. Points `p` on the boundary are not treated. |
| Proposition 2.1 (b) | Replaced | `le_pot_step`, `exists_value_eq_log` (`Potential`) | Under the same conditions some `p` with all `p_k` in `(0, 1)` has value at least `ln ρ`, hence equal to it. The pair laws `π_k` do not occur. |

## Section 3

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Lemma 3.1, the shape of `Ω` | Replaced | none needed | `pot` is used only for `M` with positive entries and on the whole open square. See difference 2. |
| Lemma 3.2, the sign of `E_pq` | Replaced | `log_mixed` (`Potential`) | A pointwise inequality for `pot0` whose hypothesis is the sign of `det(M) (e^x' - e^x)(e^y' - e^y)`. No derivative of `E` is formed. |
| Corollary 3.3, the inequality | Replaced | `pot_four_point_neg`, `pot_four_point_pos` (`Potential`) | The weak inequality for `pot`, for `M` with positive entries and `p ≤ p'`, `q ≤ q'` in `(0, 1)`. |
| Corollary 3.3, the strict last claim | Replaced | `step_neg`, `step_pos` (`OneLetter`) | Strict inequalities along vectors that are not parallel, for symmetric `M` with `Ty i`. They serve the only use of the strict claim, in Section 7.2. |

## Section 4

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Lemma 4.1, `F-` is the edge set of a Hamiltonian cycle | Proved | `isCMinus_minusPerm` (`Cycles`) | For `n ≥ 3`, by an explicit arrangement. |
| Lemma 4.1, the maximum | Replaced | `sum_le_of_isCMinus` (`Cycles`) | For symmetric `c` on all pairs and `n ≥ 3`, with the inequality (4.1) assumed for all `i ≤ i'`, `j ≤ j'`, equal indices included. `proof.md` asks for it only when the four pairs consist of distinct indices. |
| Lemma 4.2, `F+` is the edge set of a Hamiltonian cycle | Proved | `isCPlus_plusPerm` (`Cycles`) | For `n ≥ 3`, by the arrangement `1, 3, 5, …, 6, 4, 2`. |
| Lemma 4.2, the maximum | Replaced | `sum_le_of_isCPlus` (`Cycles`) | As for Lemma 4.1, with the inequality (4.2) assumed for equal indices too. |
| Reversal of a segment, and the induction on the paths `P_k` | Replaced | `pathSum_exchange`, `path_le`, `cycSum_le_of_greedy` (`Cycles`) | One induction on paths serves both lemmas. `C-` is `C+` after the relabelling `minusFun`. |

## Section 5

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Part A (iii) | Proved | `indep_det_zero` (`PartA`) | From `trace_prod_of_det_zero`: a product of matrices `D M` with `det M = 0` is a multiple of its first factor, and the multiple is the product of the traces of the other factors. The vector `v` with `M = v vᵀ` is not used. |
| Reduction to positive symmetric `M` | Replaced | `trace_le_of_cmp`, `continuous_trace` (`PartA`) | The passage to nonnegative `M` for any open condition on `det M`, by a limit and a conjugation. |
| Parts A (i) and (ii) | Proved | `max_det_neg`, `max_det_pos` (`PartA`) | As in `proof.md`: `exists_value`, sorting (`site_sum_sort`, `cycSum_relabel`), the cycle lemma, `value_le`. |
| The four-letter identity | Proved | `four_letter` (`PartA`) | For every real `M` and all real `s_a, t_a, s_b, t_b`, by expanding both sides. The matrix `J` is not used. |
| The case `n = 4` and the strict failure | Proved | `sign_exact`, `four_minus`, `four_plus` (`PartA`) | For nonnegative `M` and positive `s_a, t_a, s_b, t_b`: on `D_a, D_a, D_b, D_b` the cycle `C-` has the trace and spectral radius of `a, b, a, b`, and `C+` those of `a, a, b, b`. If also `βγ > 0` and `t_a/s_a ≠ t_b/s_b`, both numbers of the two words differ strictly, in the direction given by the sign of `det M ≠ 0`. |

## Section 6

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| The lap equations describe the map | Proved | `coupled_lap_iff`, `recurrence_lap_iff` (`Laps`) | For odd natural `x_i, y_i`, with `b, e ≥ 1` in (B1) and `a ≥ 1` in (B2). |
| Halving words consist of letters | Proved | `lap_letters` (`Laps`) | For a family with the hypotheses of Part B and odd `N`. |
| A lap may be started at any state | Proved | `realizable_rotate` (`Supplement`) | For every word of length `L ≥ 1` and every shift. |
| The direction of a cyclic word does not matter | Proved | `realizable_reverse` (`Supplement`) | For a word of `L ≥ 1` letters of a family with the hypotheses of Part B. |
| Lemma 6.1, state form | Replaced | `isStep_iff`, `IsLapWord.states`, `exists_odd_solution`, `chain_iterate` (`Laps`) | `isStep_iff` is the coordinate form of one step (6.3). A lap gives a closed sequence of positive states. For a closed chain of `L ≥ 1` steps with `Ty i₀ M` and a nonnegative offset vector `κ` with at least one positive coordinate, `chain_iterate` gives `z_0 = P z_0 + v` for a nonnegative vector `v` with at least one positive coordinate. It does not state the sum defining `v(κ)`. The way back is stated for the solution in `exists_odd_solution`, if it is positive. |
| Lemma 6.2, parity | Replaced | `exists_odd_multiple`, `exists_odd_solution` (`Laps`) | `exists_odd_multiple`: let a finite square linear system with integer coefficients be injective modulo `2`, and let the all-ones vector solve it modulo `2`. Then for some positive odd `N` the system with `N` times the right side has an integer solution with all coordinates odd. `exists_odd_solution` applies this to the lap equations. The odd determinant and Cramer's rule are used in the proof. Uniqueness and the form in lowest terms are not stated. |
| Lemma 6.3, `ρ(P) ≠ 1` | Proved | `specRadius_word_ne_one` (`Laps`) | By another argument: a positive left eigenvector `l` and the solution `z` give `(1 - ρ(P)) (l z) > 0`. |
| Theorem B, first claim | Proved | `realizable_iff` (`Laps`) | For a word of `L ≥ 1` letters of a family with the hypotheses of Part B, with `chain_left` for one direction and `chain_pos` for the other. |
| Theorem B, second claim | Proved | `second_claim`, `specRadius_lt_one_iff`, `wordMatrix_det` (`PartB`) | For every word of length `L ≥ 1` and a family with the hypotheses of Part B. |
| The remark that `Q` is an integer matrix | Proved | `exists_integer_matrix` (`Supplement`) | For every word and either family. |
| Theorem B, third claim | Proved | `one_ordering`, `wordMatrix_comp`, `neighbours_rev`, `HalvingFamily.IsValid.det_ne_zero` (`PartB`) | For `L ≥ 3` letters, ranked by `t/s`, of a family with the hypotheses of Part B. |

## Section 7

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| `h(k, l) = h(l, k)` and `h(k, k) = r_k` | Replaced | `specRadius_mul_comm`, `specRadius_mul_self` (`PartC`) | `ρ(XY) = ρ(YX)` and `ρ(XX) = ρ(X)²` for matrices with `Ty i`. |
| (7.1) | Replaced | `wordMatrix_eq_cyclic` (`PartC`), `exists_symmetric` (`Rates`) | `P(w)` is the cyclic product in reverse order, and `M` can be made symmetric without a change of `ρ`. |
| (7.2) and (7.3) | Replaced | `psi`, `psi_le` (`OneLetter`), `pair_value_le` (`Rates`) | For two letters only the inequality at a test point is proved, for `M` with positive entries. For one letter `psi` takes the place of the value at the maximiser. |
| Lemma 7.1 | Replaced | `ratio_eq_of_parallel` (`OneLetter`) | If positive eigenvectors of `D M` and `D' M` are parallel, then `t/s = t'/s'`. The points `p_k` do not occur. |
| Lemma 7.2 | Proved | `log_eq_sum_of_ratio_eq` (`OneLetter`), `log_cyclic_of_ratio_eq` (`Rates`) | For cyclic products of `n ≥ 1` factors `D_i M`, `M` with `Ty i`: if all ratios are equal, `ln ρ` is the sum of the `ln ρ(D_i M)`. |
| Section 7.2, `det M < 0` | Proved | `sum_log_le_of_det_neg` (`OneLetter`), `log_cyclic_of_det_neg` (`Rates`), `lower_of_det_neg` (`PartC`) | `m(μ) ≤ rate(w)`, strict if and only if two letters of `w` have different `t/s`. |
| Section 7.2, `det M > 0` | Proved | `log_le_sum_of_det_pos` (`OneLetter`), `log_cyclic_of_det_pos` (`Rates`), `upper_of_det_pos` (`PartC`) | `rate(w) ≤ m(μ)`, strict if and only if two letters of `w` have different `t/s`. |
| Lemma 7.3, and Lemma 7.4 on `h` | Replaced | `log_le_opposite_of_pos`, `log_cyclic_le_opposite` (`Rates`) | Neither the bound by `Σ h(l_i, l_{i+1})` nor the submodularity of `h` is stated. The opposite pairing is applied to `pot` at the maximising point, and `pair_value_le` gives the bound by opposite pairs for positive symmetric `M`. A limit gives it for every `M` with `Ty i` and `det M < 0`. |
| Lemma 7.5, opposite pairing | Replaced | `sum_le_opposite` (`Rates`) | For any real function `c` of two indices with `c i j + c i' j' ≤ c i j' + c i' j` whenever `i ≤ i'` and `j ≤ j'`. |
| Lemma 7.6, the sum for `M(μ)` | Replaced | `exists_quantile_word` (`Quantile`) | For admissible `L ≥ 1` some word `a` with frequencies exactly `μ` and nondecreasing `t/s` has `L M(μ) = Σ h(a_i, a_{L+1-i})`. The order of `a` among equal ratios is not stated. |
| Lemma 7.6, ties do not matter | Replaced | `upperRate_eq_of_ranking` (`Supplement`) | Proved for `det M < 0`, the only case in which `M(μ)` is used, from the set of limits of rates. |
| `rate(w) ≤ M(μ)` for `det M < 0` | Proved | `upper_of_det_neg` (`PartC`) | Stated for `ln ρ(P(w)) = L rate(w) ln 2`. |
| Lemma 7.7, blocks | Replaced | `exists_near_pow`, `Near.mul`, `Near.log`, `exists_grouped` (`Blocks`) | For a finite list of indices of matrices with `Ty i` there is a constant `C` such that every list of these indices can be reordered so that `ln ρ` of the product differs from the sum of the `ln ρ` of the factors by at most `C`. The constant `χ` and the bound `2 J ln χ` are not stated. |
| Admissible lengths are the positive multiples of `L_0` | Replaced | `admissible_mul` (`PartC`) | For every natural `m`, the product of `m` and the denominators of the `μ_k` satisfies `IsAdmissible`. For `m ≥ 1` it is an admissible length. That `L_0` is the least one is not stated. |
| The block word, (7.4) | Replaced | `exists_low_word` (`PartC`) | Some ordering of a word over `K` has `ln ρ` within a constant of `Σ ln ρ(D_i M)`, where the constant depends on `M` and `K` only. |
| The pair word, (7.5) | Replaced | `exists_pairs` (`Blocks`), `exists_high_word` (`PartC`) | The same for the sum over opposite pairs. |
| The mixed word, (7.6) | Replaced | `exists_swap_bound`, `exists_between` (`Blocks`), `exists_word_between` (`PartC`) | For every admissible `L ≥ 1` and every `x` in `[m(μ), M(μ)]` some word with frequencies `μ` has `ln ρ` within a constant of `L x ln 2`. |
| Part C (i) | Proved | `partC_neg`, `mem_rateLimits`, `realizable_iff_logRad` (`PartC`) | All assertions. |
| Part C (ii) | Proved | `partC_pos`, `exists_word_of_mean` (`PartC`) | All assertions, and that `m(μ)` is itself a limit of rates. |
| The two remarks on the condition `L ≥ 1` | Replaced | `partC_neg`, `partC_pos` (`PartC`) | A family with the hypotheses of Part B, a finite set `K` of its letters and a rational frequency vector on `K` with positive weights are given. Every word of length `L ≥ 1` with these frequencies is realizable if `det M < 0` and `M(μ) ≤ 0`, or if `det M > 0` and `m(μ) ≤ 0`. The two examples of the remarks, with their constant laps and the values of `m(μ)`, are not stated. No proof uses them. In Lean `Realizable` is defined only for words of length `L ≥ 1`, so the question does not arise for the empty word. |

## Section 8

| Step of `proof.md` | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| The formula for `r_k` | Proved | `letterRate_eq`, `rad_eq` (`PartD`) | For every natural number `k`. |
| `r(x)` for real `x`, its derivative and strict convexity | Replaced | `rad_sq_le`, `rate_convex` (`PartD`) | `2 r_{k+1} ≤ r_k + r_{k+2}` for natural `k`. |
| `1 ≤ j < log₂(a+b) < j+1` and `r_j > 0 > r_{j+1}` | Proved | `floor_spec`, `rate_sign` (`PartD`) | `floor_spec` gives `1 ≤ j` and `2^j < a + b < 2^(j+1)`, for `a, b ≥ 1` with `a + b` odd. |
| `θ(a, b)` lies in `(j, j+1)` | Proved | `halvingFloor_mem` (`Supplement`) | For `a, b ≥ 1` with `a + b` odd. |
| `r_k ≥ lin(k)` | Replaced | `secant_le` (`PartD`) | For all natural `j` and `k`; not for real `x`. |
| The floor and its sharpness | Proved | `partD` (`PartD`) | Part D as stated. |
| The remark on laps that repeat a shorter cycle | Replaced | none needed | A cycle in Lean (`IsCycle`) may have any length `L ≥ 1` that is a period, so the remark is not used and not proved. |

## Sections 9 and 10

Section 9 makes no claim. Section 10 describes the external script. No step of `proof.md` uses it, and Lean
has no counterpart to it.

The theorems of `Supplement.lean` are side statements of `proof.md`. No proof of a compared theorem uses them.
