/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.Supplement

/-!
# The compared theorems

The statements of `Challenge.lean`, proved. The last theorem of the file is the conjunction of the others.

Throughout, `M` is a real 2 by 2 matrix, `D_i = diag(s_i, t_i)` a diagonal matrix with positive
entries (the four-letter identity needs no sign condition), `ρ` the spectral radius and `log₂` the
logarithm to base `2`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

/-! ### A. Cyclic arrangements -/

/-- **The cycles `C-` and `C+`.** For every `n ≥ 3` there is an arrangement of `n` indices that runs along
`C-`, and the arrangement `1, 3, 5, …, 6, 4, 2` (odd labels upwards, then even labels downwards) runs
along `C+`: at the position `k = 0, …, n - 1` it has the label `2k + 1` if `2k < n`, and the label
`2(n - k)` otherwise. -/
theorem extremal_cycles_exist (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (∃ g : Equiv.Perm (Fin n), IsCMinus g) ∧
    ∃ g : Equiv.Perm (Fin n), IsCPlus g ∧
      ∀ k : Fin n, (g k : ℕ) + 1 = if 2 * (k : ℕ) < n then 2 * (k : ℕ) + 1 else 2 * (n - (k : ℕ)) := by
  refine ⟨⟨_, isCMinus_minusPerm hn⟩, plusPerm n, isCPlus_plusPerm hn, fun k => ?_⟩
  have hk := k.isLt
  change plusFun n k + 1 = _
  unfold plusFun
  split_ifs <;> omega

/-- **Trace and spectral radius depend only on the cycle.** Let `M` be nonnegative, `n ≥ 3` and all
`s_i, t_i > 0`. If two arrangements have the same pairs of neighbours, then their products have the
same trace and the same spectral radius. In particular rotations and the reversal change neither. -/
theorem cycle_determines_product (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (g g' : Equiv.Perm (Fin n)) (hg : ∀ i j, Neighbours g i j ↔ Neighbours g' i j) :
    (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
    specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g') := by
  exact cycle_determines M hM n hn s t hs ht g g' hg

/-- **Part A (i).** Let `M` be a real 2 by 2 matrix with nonnegative entries, `n ≥ 3`, and let the
positive diagonal matrices `D_i = diag(s_i, t_i)` be numbered with `t_i / s_i` nondecreasing. If
`det M < 0`, then the trace and the spectral radius of the cyclic product are both maximal at the
cycle `C-`. -/
theorem partA_det_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hrank : Monotone fun i => t i / s i) (hdet : M.det < 0)
    (g : Equiv.Perm (Fin n)) (hg : IsCMinus g) (g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) := by
  exact max_det_neg M hM n hn s t hs ht hrank hdet g hg g'

/-- **Part A (ii).** Let `M` be a real 2 by 2 matrix with nonnegative entries, `n ≥ 3`, and let the
positive diagonal matrices `D_i = diag(s_i, t_i)` be numbered with `t_i / s_i` nondecreasing. If
`det M > 0`, then the trace and the spectral radius of the cyclic product are both maximal at the
cycle `C+`. -/
theorem partA_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hrank : Monotone fun i => t i / s i) (hdet : 0 < M.det)
    (g : Equiv.Perm (Fin n)) (hg : IsCPlus g) (g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) := by
  exact max_det_pos M hM n hn s t hs ht hrank hdet g hg g'

/-- **Part A (iii).** Let `M` be nonnegative, `n ≥ 3` and all `s_i, t_i > 0`. If `det M = 0`, then the
trace and the spectral radius of the cyclic product do not depend on the arrangement. -/
theorem partA_det_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hdet : M.det = 0) (g g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
    specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g') := by
  exact indep_det_zero M hM n hn s t hs ht hdet g g'

/-- **The four-letter identity.** For every real 2 by 2 matrix `M = [[α, β], [γ, δ]]`,
`D_a = diag(s_a, t_a)` and `D_b = diag(s_b, t_b)`,
`Z(a,b,a,b) - Z(a,a,b,b) = -det(M) β γ (s_a t_b - s_b t_a)²`. No sign condition is needed. -/
theorem four_letter_identity (M : Matrix (Fin 2) (Fin 2) ℝ) (sa ta sb tb : ℝ) :
    (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace -
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace =
      -M.det * (M 0 1 * M 1 0) * (sa * tb - sb * ta) ^ 2 := by
  exact four_letter M sa ta sb tb

/-- **The sign condition is exact.** Let `M` be nonnegative with `β γ > 0`, and let `D_a, D_b` be
diagonal matrices with positive entries and `t_a / s_a ≠ t_b / s_b`, each used twice.

* If `det M > 0`, the trace and the spectral radius of the product along `a,b,a,b` are both strictly
  smaller than those along `a,a,b,b`. If `det M < 0`, both are strictly larger.
* Suppose moreover `t_a / s_a < t_b / s_b`, and number the four matrices `D_1 = D_2 = D_a`,
  `D_3 = D_4 = D_b`. If `det M > 0`, trace and spectral radius are both strictly smaller at `C-` than
  at `C+`. If `det M < 0`, both are strictly smaller at `C+` than at `C-`. -/
theorem sign_condition_exact (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hoff : 0 < M 0 1 * M 1 0) (sa ta sb tb : ℝ) (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb) (htb : 0 < tb)
    (hne : ta / sa ≠ tb / sb) :
    (0 < M.det →
      (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace ∧
      specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M) <
        specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M)) ∧
    (M.det < 0 →
      (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace ∧
      specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M) <
        specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M)) ∧
    (ta / sa < tb / sb → ∀ g g' : Equiv.Perm (Fin 4), IsCMinus g → IsCPlus g' →
      (0 < M.det →
        (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace <
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace ∧
        specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g) <
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g')) ∧
      (M.det < 0 →
        (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace <
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace ∧
        specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g') <
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g))) := by
  obtain ⟨h1, h2⟩ := sign_exact M hM hoff sa ta sb tb hsa hta hsb htb hne
  refine ⟨h1, h2, fun _ g g' hg hg' => ?_⟩
  have e1 := four_minus M hM sa ta sb tb hsa hta hsb htb g hg
  have e2 := four_plus M hM sa ta sb tb hsa hta hsb htb g' hg'
  rw [e1.1, e1.2, e2.1, e2.2]
  exact ⟨h1, h2⟩

/-! ### B. Closed laps -/

/-- **Lap equations and the coupled map (B1).** Let `b, e ≥ 1` and let `x_i, y_i` be positive odd
integers indexed modulo `L ≥ 1`. The lap equations with exponents `(w_i, v_i)` hold if and only if the
map `(x, y) ↦ (odd(a x + b y + c), odd(e x + d y + f))` sends each state to the next one and `w_i, v_i`
are the exponents of `2` that it divides out. -/
theorem coupled_lap_iff_map (a b e d c f : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (L : ℕ) [NeZero L]
    (x y : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (w : Fin L → ℕ × ℕ) :
    (∀ i, 2 ^ (w i).1 * x (i + 1) = a * x i + b * y i + c ∧
        2 ^ (w i).2 * y (i + 1) = e * x i + d * y i + f) ↔
      ∀ i, (x (i + 1) = oddPart (a * x i + b * y i + c) ∧
          y (i + 1) = oddPart (e * x i + d * y i + f)) ∧
        (w i).1 = padicValNat 2 (a * x i + b * y i + c) ∧
        (w i).2 = padicValNat 2 (e * x i + d * y i + f) := by
  exact coupled_lap_iff a b e d c f hb he L x y hx hy w

/-- **Lap equations and the recurrence (B2).** Let `a, b ≥ 1` and let `x_i` be positive odd integers
indexed modulo `L ≥ 1`. The lap equations with exponents `w_i` hold if and only if `x` is a cycle of
`x_{n+1} = odd(a x_n + b x_{n-1} + c)` and `w_i` is the exponent of `2` divided out at step `i`. -/
theorem recurrence_lap_iff_cycle (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℕ) [NeZero L]
    (x : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (w : Fin L → ℕ) :
    (∀ i, 2 ^ w i * x (i + 1) = a * x i + b * x (i - 1) + c) ↔
      IsCycle a b c x ∧ ∀ i, w i = padicValNat 2 (a * x i + b * x (i - 1) + c) := by
  exact recurrence_lap_iff a b c ha L x hx w

/-- **Halving words consist of letters.** For a family with the stated hypotheses and an odd
multiplier `N`, every halving word of a closed lap uses only letters of the family, so every number of
halvings is at least `1`. -/
theorem lap_word_letters (F : HalvingFamily) (hF : F.IsValid) (N : ℕ) (hN : Odd N) (L : ℕ) [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : F.IsLapWord N w) :
    ∀ i, F.IsLetter (w i) := by
  exact lap_letters F hF N hN L w hw

/-- **Part B, the criterion.** For a word of `L ≥ 1` letters of a family (B1) or (B2), let `P` be its
product, `S` its total number of halvings and `Q = 2^S P`. The word is realizable if and only if
`ρ(P) < 1`, and this holds if and only if both `tr Q < 2^S + (det M)^L` and `|det M|^L < 2^S`. -/
theorem partB_realizable_iff (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : ∀ i, F.IsLetter (w i)) :
    (F.Realizable w ↔ specRadius (wordMatrix F.matrix w) < 1) ∧
    (specRadius (wordMatrix F.matrix w) < 1 ↔
      ((2 : ℝ) ^ totalHalvings w • wordMatrix F.matrix w).trace <
          2 ^ totalHalvings w + F.matrix.det ^ L ∧
        |F.matrix.det| ^ L < 2 ^ totalHalvings w) := by
  exact ⟨realizable_iff hF w hw, second_claim hF w⟩

/-- **Part B, one ordering decides.** Let `l_1, …, l_L` be `L ≥ 3` letters of a family, repetitions
allowed, numbered with `t/s` nondecreasing. The orderings of this multiset are the words `l ∘ σ` for
the permutations `σ`. The determinant of `M` is not `0`. If `det M < 0`, every ordering is realizable
if and only if the ordering along `C-` is; if `det M > 0`, every ordering is realizable if and only if
the ordering along `C+` is. -/
theorem partB_one_ordering (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (l : Fin L → ℕ × ℕ) (hl : ∀ i, F.IsLetter (l i)) (hrank : Monotone fun i => ratio (l i)) :
    F.matrix.det ≠ 0 ∧
    (F.matrix.det < 0 → ∀ g : Equiv.Perm (Fin L), IsCMinus g →
      ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) ∧
    (0 < F.matrix.det → ∀ g : Equiv.Perm (Fin L), IsCPlus g →
      ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) := by
  exact one_ordering hF hL l hl hrank

/-! ### C. Long words -/

/-- **Part C (i).** Let `K` be a finite set of letters of a family (B1) or (B2), `μ` a rational
frequency vector on `K` with all `μ_k > 0`, and `ks` any ranking of `K` by `t/s`. Suppose `det M < 0`.

* Every word `w` of length `L ≥ 1` with frequencies exactly `μ` has `m(μ) ≤ rate(w) ≤ M(μ)`, and the
  left inequality is strict if and only if not all letters of `w` have the same `t/s`.
* The set of limits of `rate(w)` as `L → ∞` is exactly `[m(μ), M(μ)]`.
* If `m(μ) ≥ 0`, no such word is realizable. If `M(μ) ≤ 0`, every such word of
  length `L ≥ 1` is realizable.
* If `m(μ) < 0 < M(μ)`, then at every admissible length `L ≥ 1` above a bound both kinds of word
  occur. The bound is chosen before the family `F'`, which may be any valid family with the same matrix `M`
  for which the members of `K` are letters. So it depends only on `M`, `K` and `μ`. -/
theorem partC_det_neg (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
    (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ)
    (ks : List (ℕ × ℕ)) (hks : IsRanking K ks) (hdet : F.matrix.det < 0) :
    (∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w →
      meanRate F.matrix K μ ≤ wordRate F.matrix w ∧
      wordRate F.matrix w ≤ upperRate F.matrix μ ks ∧
      (meanRate F.matrix K μ < wordRate F.matrix w ↔ ∃ i j, ratio (w i) ≠ ratio (w j))) ∧
    rateLimits F.matrix K μ = Set.Icc (meanRate F.matrix K μ) (upperRate F.matrix μ ks) ∧
    (0 ≤ meanRate F.matrix K μ → ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ),
      HasFrequencies K μ w → ¬ F.Realizable w) ∧
    (upperRate F.matrix μ ks ≤ 0 → ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ),
      HasFrequencies K μ w → F.Realizable w) ∧
    (meanRate F.matrix K μ < 0 → 0 < upperRate F.matrix μ ks →
      ∃ L₀ : ℕ, ∀ F' : HalvingFamily, F'.IsValid → F'.matrix = F.matrix → (∀ k ∈ K, F'.IsLetter k) →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsAdmissible K μ L →
          (∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ F'.Realizable w) ∧
          ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w) := by
  exact partC_neg F hF K hK μ hμ ks hks hdet

/-- **Part C (ii).** Let `K` be a finite set of letters of a family and `μ` a rational frequency vector
on `K` with all `μ_k > 0`. Suppose `det M > 0` (this occurs only in (B1), since `det M = -b < 0` in
(B2)).

* Every word `w` of length `L ≥ 1` with frequencies exactly `μ` has `rate(w) ≤ m(μ)`, and the
  inequality is strict if and only if not all letters of `w` have the same `t/s`.
* `m(μ)` is the supremum of the limits of the rates, and it is itself such a limit.
* Every word with frequencies `μ`, of every length `L ≥ 1`, is realizable if and only if `m(μ) ≤ 0`.
* If `m(μ) > 0`, then a word that is not realizable occurs at every admissible length `L ≥ 1`
  above a bound. The bound is chosen before the family `F'`, as in Part C (i). -/
theorem partC_det_pos (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
    (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ)
    (hdet : 0 < F.matrix.det) :
    (∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w →
      wordRate F.matrix w ≤ meanRate F.matrix K μ ∧
      (wordRate F.matrix w < meanRate F.matrix K μ ↔ ∃ i j, ratio (w i) ≠ ratio (w j))) ∧
    IsLUB (rateLimits F.matrix K μ) (meanRate F.matrix K μ) ∧
    meanRate F.matrix K μ ∈ rateLimits F.matrix K μ ∧
    ((∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w → F.Realizable w) ↔
      meanRate F.matrix K μ ≤ 0) ∧
    (0 < meanRate F.matrix K μ →
      ∃ L₀ : ℕ, ∀ F' : HalvingFamily, F'.IsValid → F'.matrix = F.matrix → (∀ k ∈ K, F'.IsLetter k) →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsAdmissible K μ L →
          ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w) := by
  exact partC_pos F hF K hK μ hμ hdet

/-! ### D. The floor for the recurrence -/

/-- **Part D.** Let `a, b ≥ 1` with `a + b` odd, and `θ(a, b) = j + r_j / (r_j - r_{j+1})` with
`j = ⌊log₂(a + b)⌋`.

* `r_k = log₂(a + √(a² + 4 b 2^k)) - k - 1` for every natural number `k`.
* Every cycle of positive odd integers of `x_{n+1} = odd(a x_n + b x_{n-1} + c)`, for every positive
  odd `c`, has `S / L > θ(a, b)`.
* No larger constant works for all positive odd `c`: for every real `θ' > θ(a, b)` there are a positive
  odd `c` and a cycle for this `c` with `S / L < θ'`. -/
theorem partD_sharp_floor (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)) :
    (∀ k : ℕ, letterRate (HalvingFamily.recurrence a b).matrix (k, 0) =
      Real.logb 2 (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) - k - 1) ∧
    (∀ c : ℕ, Odd c → ∀ (L : ℕ) [NeZero L] (x : Fin L → ℕ), IsCycle a b c x →
      halvingFloor a b < (cycleHalvings a b c x : ℝ) / L) ∧
    ∀ θ' : ℝ, halvingFloor a b < θ' →
      ∃ c : ℕ, Odd c ∧ ∃ (L : ℕ) (_ : NeZero L) (x : Fin L → ℕ), IsCycle a b c x ∧
        (cycleHalvings a b c x : ℝ) / L < θ' := by
  exact partD a b ha hb hab

/-! ### The whole theorem -/

/-- **The whole theorem.** The conjunction of the statements above, each with its own hypotheses:
the cycles `C-` and `C+`, Part A (i), (ii), (iii), the four-letter identity and the exactness of the
sign condition; the link between lap equations and maps, and Part B; Part C (i), (ii); Part D. -/
theorem det_sign_extremal_cyclic_orders_and_halving_maps :
    (∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n),
      (∃ g : Equiv.Perm (Fin n), IsCMinus g) ∧
      ∃ g : Equiv.Perm (Fin n), IsCPlus g ∧
        ∀ k : Fin n, (g k : ℕ) + 1 = if 2 * (k : ℕ) < n then 2 * (k : ℕ) + 1 else 2 * (n - (k : ℕ))) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (g g' : Equiv.Perm (Fin n)) (hg : ∀ i j, Neighbours g i j ↔ Neighbours g' i j),
      (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
      specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g')) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hrank : Monotone fun i => t i / s i) (hdet : M.det < 0)
      (g : Equiv.Perm (Fin n)) (hg : IsCMinus g) (g' : Equiv.Perm (Fin n)),
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
        specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g)) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hrank : Monotone fun i => t i / s i) (hdet : 0 < M.det)
      (g : Equiv.Perm (Fin n)) (hg : IsCPlus g) (g' : Equiv.Perm (Fin n)),
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
        specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g)) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hdet : M.det = 0) (g g' : Equiv.Perm (Fin n)),
      (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
      specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g')) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (sa ta sb tb : ℝ),
      (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace -
          (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace =
        -M.det * (M 0 1 * M 1 0) * (sa * tb - sb * ta) ^ 2) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (hoff : 0 < M 0 1 * M 1 0) (sa ta sb tb : ℝ) (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb) (htb : 0 < tb)
      (hne : ta / sa ≠ tb / sb),
      (0 < M.det →
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace <
          (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace ∧
        specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M) <
          specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M)) ∧
      (M.det < 0 →
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace <
          (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace ∧
        specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M) <
          specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M)) ∧
      (ta / sa < tb / sb → ∀ g g' : Equiv.Perm (Fin 4), IsCMinus g → IsCPlus g' →
        (0 < M.det →
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace <
            (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace ∧
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g) <
            specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g')) ∧
        (M.det < 0 →
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace <
            (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace ∧
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g') <
            specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g)))) ∧
    (∀ (a b e d c f : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (L : ℕ) [NeZero L]
      (x y : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (w : Fin L → ℕ × ℕ),
      (∀ i, 2 ^ (w i).1 * x (i + 1) = a * x i + b * y i + c ∧
          2 ^ (w i).2 * y (i + 1) = e * x i + d * y i + f) ↔
        ∀ i, (x (i + 1) = oddPart (a * x i + b * y i + c) ∧
            y (i + 1) = oddPart (e * x i + d * y i + f)) ∧
          (w i).1 = padicValNat 2 (a * x i + b * y i + c) ∧
          (w i).2 = padicValNat 2 (e * x i + d * y i + f)) ∧
    (∀ (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℕ) [NeZero L]
      (x : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (w : Fin L → ℕ),
      (∀ i, 2 ^ w i * x (i + 1) = a * x i + b * x (i - 1) + c) ↔
        IsCycle a b c x ∧ ∀ i, w i = padicValNat 2 (a * x i + b * x (i - 1) + c)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (N : ℕ) (hN : Odd N) (L : ℕ) [NeZero L]
      (w : Fin L → ℕ × ℕ) (hw : F.IsLapWord N w),
      ∀ i, F.IsLetter (w i)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L]
      (w : Fin L → ℕ × ℕ) (hw : ∀ i, F.IsLetter (w i)),
      (F.Realizable w ↔ specRadius (wordMatrix F.matrix w) < 1) ∧
      (specRadius (wordMatrix F.matrix w) < 1 ↔
        ((2 : ℝ) ^ totalHalvings w • wordMatrix F.matrix w).trace <
            2 ^ totalHalvings w + F.matrix.det ^ L ∧
          |F.matrix.det| ^ L < 2 ^ totalHalvings w)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
      (l : Fin L → ℕ × ℕ) (hl : ∀ i, F.IsLetter (l i)) (hrank : Monotone fun i => ratio (l i)),
      F.matrix.det ≠ 0 ∧
      (F.matrix.det < 0 → ∀ g : Equiv.Perm (Fin L), IsCMinus g →
        ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) ∧
      (0 < F.matrix.det → ∀ g : Equiv.Perm (Fin L), IsCPlus g →
        ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g)))) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
      (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ)
      (ks : List (ℕ × ℕ)) (hks : IsRanking K ks) (hdet : F.matrix.det < 0),
      (∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w →
        meanRate F.matrix K μ ≤ wordRate F.matrix w ∧
        wordRate F.matrix w ≤ upperRate F.matrix μ ks ∧
        (meanRate F.matrix K μ < wordRate F.matrix w ↔ ∃ i j, ratio (w i) ≠ ratio (w j))) ∧
      rateLimits F.matrix K μ = Set.Icc (meanRate F.matrix K μ) (upperRate F.matrix μ ks) ∧
      (0 ≤ meanRate F.matrix K μ → ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ),
        HasFrequencies K μ w → ¬ F.Realizable w) ∧
      (upperRate F.matrix μ ks ≤ 0 → ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ),
        HasFrequencies K μ w → F.Realizable w) ∧
      (meanRate F.matrix K μ < 0 → 0 < upperRate F.matrix μ ks →
        ∃ L₀ : ℕ, ∀ F' : HalvingFamily, F'.IsValid → F'.matrix = F.matrix → (∀ k ∈ K, F'.IsLetter k) →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsAdmissible K μ L →
            (∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ F'.Realizable w) ∧
            ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
      (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ)
      (hdet : 0 < F.matrix.det),
      (∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w →
        wordRate F.matrix w ≤ meanRate F.matrix K μ ∧
        (wordRate F.matrix w < meanRate F.matrix K μ ↔ ∃ i j, ratio (w i) ≠ ratio (w j))) ∧
      IsLUB (rateLimits F.matrix K μ) (meanRate F.matrix K μ) ∧
      meanRate F.matrix K μ ∈ rateLimits F.matrix K μ ∧
      ((∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w → F.Realizable w) ↔
        meanRate F.matrix K μ ≤ 0) ∧
      (0 < meanRate F.matrix K μ →
        ∃ L₀ : ℕ, ∀ F' : HalvingFamily, F'.IsValid → F'.matrix = F.matrix → (∀ k ∈ K, F'.IsLetter k) →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsAdmissible K μ L →
            ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w)) ∧
    (∀ (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)),
      (∀ k : ℕ, letterRate (HalvingFamily.recurrence a b).matrix (k, 0) =
        Real.logb 2 (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) - k - 1) ∧
      (∀ c : ℕ, Odd c → ∀ (L : ℕ) [NeZero L] (x : Fin L → ℕ), IsCycle a b c x →
        halvingFloor a b < (cycleHalvings a b c x : ℝ) / L) ∧
      ∀ θ' : ℝ, halvingFloor a b < θ' →
        ∃ c : ℕ, Odd c ∧ ∃ (L : ℕ) (_ : NeZero L) (x : Fin L → ℕ), IsCycle a b c x ∧
          (cycleHalvings a b c x : ℝ) / L < θ') :=
  ⟨@extremal_cycles_exist, @cycle_determines_product, @partA_det_neg, @partA_det_pos,
  @partA_det_zero, @four_letter_identity, @sign_condition_exact, @coupled_lap_iff_map,
  @recurrence_lap_iff_cycle, @lap_word_letters, @partB_realizable_iff, @partB_one_ordering,
  @partC_det_neg, @partC_det_pos, @partD_sharp_floor⟩

end SignDetDecidesCyclicOrderMaximizesSpectral
