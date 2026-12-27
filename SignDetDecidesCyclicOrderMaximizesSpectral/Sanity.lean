/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic.FinCases
public import SignDetDecidesCyclicOrderMaximizesSpectral.Main

/-!
# Witnesses and tests

1. For each compared theorem that has hypotheses, a witness: objects that satisfy all of them.
2. For each definition, a test that holds and a test that fails.

The tests under "Rates, for `M` the identity matrix" use the identity matrix in the place of `M`. The products
there are diagonal with positive diagonal entries, so the spectral radius is the largest diagonal entry. The
test of `halvingFloor` uses the matrix of the recurrence with `a = 2`, `b = 1`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral.Sanity

open SignDetDecidesCyclicOrderMaximizesSpectral
open Filter Topology

/-! ## 1. Witnesses for the hypotheses -/

/-- The cycle `1, 6, 2, 4, 3, 5` on six labels, written with indices from `0`. -/
def six_minus : Equiv.Perm (Fin 6) :=
  ⟨![0, 5, 1, 3, 2, 4], ![0, 2, 4, 3, 5, 1], by decide, by decide⟩

/-- The cycle `1, 3, 5, 6, 4, 2` on six labels, written with indices from `0`. -/
def six_plus : Equiv.Perm (Fin 6) :=
  ⟨![0, 2, 4, 5, 3, 1], ![0, 5, 1, 4, 2, 3], by decide, by decide⟩

/-- For `n = 6` the cycle `C-` is `1, 6, 2, 4, 3, 5`. -/
theorem isCMinus_six : IsCMinus six_minus := by
  unfold IsCMinus Neighbours; decide

/-- For `n = 6` the cycle `C+` is `1, 3, 5, 6, 4, 2`. -/
theorem isCPlus_six : IsCPlus six_plus := by
  unfold IsCPlus Neighbours; decide

theorem extremal_cycles_exist_nonvacuous : ∃ (n : ℕ) (_ : NeZero n) (_ : 3 ≤ n), True :=
  ⟨3, inferInstance, le_rfl, trivial⟩

theorem cycle_determines_product_nonvacuous :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : ∀ (i j : Fin 2), 0 ≤ M i j) (n : ℕ) (_ : NeZero n)
      (_ : 3 ≤ n) (s : Fin n → ℝ) (t : Fin n → ℝ) (_ : ∀ (i : Fin n), 0 < s i)
      (_ : ∀ (i : Fin n), 0 < t i) (g : Equiv.Perm (Fin n)) (g' : Equiv.Perm (Fin n))
      (_ : ∀ (i j : Fin n), Neighbours g i j ↔ Neighbours g' i j), True :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, 3, inferInstance, le_rfl, fun _ => 1, fun _ => 1,
    fun _ => one_pos, fun _ => one_pos, 1, 1, fun _ _ => Iff.rfl, trivial⟩

theorem partA_det_neg_nonvacuous :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : ∀ (i j : Fin 2), 0 ≤ M i j) (n : ℕ) (_ : NeZero n)
      (_ : 3 ≤ n) (s : Fin n → ℝ) (t : Fin n → ℝ) (_ : ∀ (i : Fin n), 0 < s i)
      (_ : ∀ (i : Fin n), 0 < t i) (_ : Monotone fun (i : Fin n) => t i / s i) (_ : M.det < 0)
      (g : Equiv.Perm (Fin n)) (_ : IsCMinus g) (_ : Equiv.Perm (Fin n)), True :=
  ⟨!![1, 1; 1, 0], by intro i j; fin_cases i <;> fin_cases j <;> simp, 6, inferInstance,
    by norm_num, fun _ => 1, fun i => (i : ℝ) + 1, fun _ => one_pos, fun i => by positivity,
    by intro i j hij; simpa using hij, by simp [Matrix.det_fin_two], six_minus, isCMinus_six, 1,
    trivial⟩

theorem partA_det_pos_nonvacuous :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : ∀ (i j : Fin 2), 0 ≤ M i j) (n : ℕ) (_ : NeZero n)
      (_ : 3 ≤ n) (s : Fin n → ℝ) (t : Fin n → ℝ) (_ : ∀ (i : Fin n), 0 < s i)
      (_ : ∀ (i : Fin n), 0 < t i) (_ : Monotone fun (i : Fin n) => t i / s i) (_ : 0 < M.det)
      (g : Equiv.Perm (Fin n)) (_ : IsCPlus g) (_ : Equiv.Perm (Fin n)), True :=
  ⟨!![2, 1; 1, 1], by intro i j; fin_cases i <;> fin_cases j <;> simp, 6, inferInstance,
    by norm_num, fun _ => 1, fun i => (i : ℝ) + 1, fun _ => one_pos, fun i => by positivity,
    by intro i j hij; simpa using hij, by norm_num [Matrix.det_fin_two], six_plus, isCPlus_six, 1,
    trivial⟩

theorem partA_det_zero_nonvacuous :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : ∀ (i j : Fin 2), 0 ≤ M i j) (n : ℕ) (_ : NeZero n)
      (_ : 3 ≤ n) (s : Fin n → ℝ) (t : Fin n → ℝ) (_ : ∀ (i : Fin n), 0 < s i)
      (_ : ∀ (i : Fin n), 0 < t i) (_ : M.det = 0) (_ : Equiv.Perm (Fin n))
      (_ : Equiv.Perm (Fin n)), True :=
  ⟨!![1, 1; 1, 1], by intro i j; fin_cases i <;> fin_cases j <;> simp, 3,
    inferInstance, le_rfl, fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, by simp [Matrix.det_fin_two], 1, 1, trivial⟩

theorem four_letter_identity_nonvacuous :
    ∃ (_ : Matrix (Fin 2) (Fin 2) ℝ) (_ : ℝ) (_ : ℝ) (_ : ℝ) (_ : ℝ), True :=
  ⟨1, 1, 1, 1, 2, trivial⟩

theorem sign_condition_exact_nonvacuous :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : ∀ (i j : Fin 2), 0 ≤ M i j) (_ : 0 < M 0 1 * M 1 0)
      (sa : ℝ) (ta : ℝ) (sb : ℝ) (tb : ℝ) (_ : 0 < sa) (_ : 0 < ta) (_ : 0 < sb) (_ : 0 < tb)
      (_ : ta / sa ≠ tb / sb), True :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, by norm_num, 1, 1, 1, 2, one_pos, one_pos, one_pos,
    two_pos, by norm_num, trivial⟩

theorem coupled_lap_iff_map_nonvacuous :
    ∃ (_ : ℕ) (b : ℕ) (e : ℕ) (_ : ℕ) (_ : ℕ) (_ : ℕ) (_ : 1 ≤ b) (_ : 1 ≤ e) (L : ℕ)
      (_ : NeZero L) (x : Fin L → ℕ) (y : Fin L → ℕ) (_ : ∀ (i : Fin L), Odd (x i))
      (_ : ∀ (i : Fin L), Odd (y i)) (_ : Fin L → ℕ × ℕ), True :=
  ⟨1, 1, 1, 0, 2, 1, le_rfl, le_rfl, 1, inferInstance, fun _ => 1, fun _ => 1, fun _ => odd_one,
    fun _ => odd_one, fun _ => (2, 1), trivial⟩

theorem recurrence_lap_iff_cycle_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (_ : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ b) (L : ℕ) (_ : NeZero L) (x : Fin L → ℕ)
      (_ : ∀ (i : Fin L), Odd (x i)) (_ : Fin L → ℕ), True :=
  ⟨2, 1, 1, by norm_num, le_rfl, 1, inferInstance, fun _ => 1, fun _ => odd_one, fun _ => 2,
    trivial⟩

/-- The recurrence with `a = 2`, `b = 1` satisfies the hypotheses of family (B2). -/
theorem isValid_recurrence : (HalvingFamily.recurrence 2 1).IsValid := by
  unfold HalvingFamily.IsValid; decide

/-- The coupled map with `M = [[1, 1], [1, 0]]` and base offsets `2, 1` satisfies the hypotheses of
family (B1). -/
theorem isValid_coupled : (HalvingFamily.coupled 1 1 1 0 2 1).IsValid := by
  unfold HalvingFamily.IsValid; decide

/-- The coupled map with `M = [[2, 1], [1, 2]]`, of determinant `3`, and base offsets `1, 1`
satisfies the hypotheses of family (B1). -/
theorem isValid_coupled_pos : (HalvingFamily.coupled 2 1 1 2 1 1).IsValid := by
  unfold HalvingFamily.IsValid; decide

/-- The constant lap `x = 1` of `x_{n+1} = odd(2 x_n + x_{n-1} + 1)`: here `4 · 1 = 2 + 1 + 1`. -/
theorem isLapWord_recurrence :
    (HalvingFamily.recurrence 2 1).IsLapWord 1 (fun _ : Fin 1 => (2, 0)) :=
  ⟨fun _ => 1, fun _ => odd_one, fun _ => ⟨rfl, rfl⟩⟩

theorem lap_word_letters_nonvacuous :
    ∃ (F : HalvingFamily) (_ : F.IsValid) (N : ℕ) (_ : Odd N) (L : ℕ) (_ : NeZero L)
      (w : Fin L → ℕ × ℕ) (_ : F.IsLapWord N w) (_ : Fin L), True :=
  ⟨.recurrence 2 1, isValid_recurrence, 1, odd_one, 1, inferInstance, fun _ => (2, 0),
    isLapWord_recurrence, 0, trivial⟩

theorem partB_realizable_iff_nonvacuous :
    ∃ (F : HalvingFamily) (_ : F.IsValid) (L : ℕ) (_ : NeZero L) (w : Fin L → ℕ × ℕ)
      (_ : ∀ (i : Fin L), F.IsLetter (w i)), True :=
  ⟨.coupled 1 1 1 0 2 1, isValid_coupled, 2, inferInstance, fun _ => (2, 1),
    fun _ => ⟨by norm_num, le_rfl⟩, trivial⟩

theorem partB_one_ordering_nonvacuous :
    ∃ (F : HalvingFamily) (_ : F.IsValid) (L : ℕ) (_ : NeZero L) (_ : 3 ≤ L) (l : Fin L → ℕ × ℕ)
      (_ : ∀ (i : Fin L), F.IsLetter (l i)) (_ : Monotone fun (i : Fin L) => ratio (l i)), True :=
  ⟨.coupled 2 1 1 2 1 1, isValid_coupled_pos, 3, inferInstance, le_rfl, fun _ => (1, 1),
    fun _ => ⟨le_rfl, le_rfl⟩, monotone_const, trivial⟩

theorem partC_det_neg_nonvacuous :
    ∃ (F : HalvingFamily) (_ : F.IsValid) (K : Finset (ℕ × ℕ)) (_ : ∀ k ∈ K, F.IsLetter k)
      (μ : ℕ × ℕ → ℚ) (_ : IsFrequencyVector K μ) (ks : List (ℕ × ℕ)) (_ : IsRanking K ks)
      (_ : F.matrix.det < 0), True :=
  ⟨.recurrence 2 1, isValid_recurrence, {(1, 0), (2, 0)},
    by intro k hk; fin_cases hk <;> exact ⟨by norm_num, rfl⟩, fun _ => 1 / 2,
    ⟨fun _ _ => by norm_num, by simp⟩, [(1, 0), (2, 0)],
    ⟨by decide, by decide, by simp [ratio]; norm_num⟩,
    by simp [HalvingFamily.matrix, Matrix.det_fin_two], trivial⟩

theorem partC_det_pos_nonvacuous :
    ∃ (F : HalvingFamily) (_ : F.IsValid) (K : Finset (ℕ × ℕ)) (_ : ∀ k ∈ K, F.IsLetter k)
      (μ : ℕ × ℕ → ℚ) (_ : IsFrequencyVector K μ) (_ : 0 < F.matrix.det), True :=
  ⟨.coupled 2 1 1 2 1 1, isValid_coupled_pos, {(1, 2), (2, 1)},
    by intro k hk; fin_cases hk <;> exact ⟨by norm_num, by norm_num⟩, fun _ => 1 / 2,
    ⟨fun _ _ => by norm_num, by simp⟩,
    by norm_num [HalvingFamily.matrix, Matrix.det_fin_two], trivial⟩

theorem partD_sharp_floor_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ b) (_ : Odd (a + b)), True :=
  ⟨2, 1, by norm_num, le_rfl, by decide, trivial⟩

/-! ## 2. Tests of the definitions -/

theorem diagMat_holds : diagMat 2 3 1 1 = 3 := by simp [diagMat]

theorem diagMat_fails : diagMat 2 3 0 1 ≠ 2 := by simp [diagMat]

theorem specRadius_holds : specRadius (diagMat 2 3) = 3 := by
  rw [specRadius_diagMat _ _ (by norm_num) (by norm_num)]; norm_num

/-- The spectral radius is not the trace. -/
theorem specRadius_fails : specRadius (diagMat 2 3) ≠ 5 := by
  rw [specRadius_holds]; norm_num

/-- `diag(1,2) M diag(3,1) M` for `M = [[0, 1], [1, 0]]` is `diag(1, 6)`. -/
theorem cyclicProduct_holds :
    cyclicProduct !![0, 1; 1, 0] ![1, 3] ![2, 1] 1 = !![1, 0; 0, 6] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [cyclicProduct, diagMat, List.ofFn_succ, Matrix.mul_apply, Fin.sum_univ_two]

theorem cyclicProduct_fails :
    cyclicProduct !![0, 1; 1, 0] ![1, 3] ![2, 1] 1 ≠ 1 := by
  rw [cyclicProduct_holds]
  intro h
  have := congrFun (congrFun h 1) 1
  norm_num at this

/-- The last position is followed by the first one. -/
theorem neighbours_holds : Neighbours (1 : Equiv.Perm (Fin 6)) 0 5 := by
  unfold Neighbours; decide

theorem neighbours_fails : ¬ Neighbours (1 : Equiv.Perm (Fin 6)) 0 2 := by
  unfold Neighbours; decide

theorem isCMinus_holds : IsCMinus six_minus := isCMinus_six

theorem isCMinus_fails : ¬ IsCMinus six_plus := by
  unfold IsCMinus Neighbours; decide

theorem isCPlus_holds : IsCPlus six_plus := isCPlus_six

theorem isCPlus_fails : ¬ IsCPlus six_minus := by
  unfold IsCPlus Neighbours; decide

/-- `12 = 2² · 3`. -/
theorem oddPart_holds : oddPart 12 = 3 := by
  have h : padicValNat 2 12 = 2 := by
    rw [show 12 = 2 ^ 2 * 3 by norm_num, padicValNat_base_pow_mul (by norm_num) (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
  simp [oddPart, h]

/-- All factors `2` are divided out, not only one. -/
theorem oddPart_fails : oddPart 12 ≠ 6 := by rw [oddPart_holds]; norm_num

theorem isValid_holds : (HalvingFamily.coupled 1 1 1 0 2 1).IsValid := isValid_coupled

/-- The coefficients `a = b = 1` have an even sum. -/
theorem isValid_fails : ¬ (HalvingFamily.recurrence 1 1).IsValid := by
  unfold HalvingFamily.IsValid; decide

theorem matrix_holds : (HalvingFamily.recurrence 2 1).matrix 0 0 = 2 := by
  simp [HalvingFamily.matrix]

theorem matrix_fails : (HalvingFamily.coupled 1 1 1 0 2 1).matrix 1 0 ≠ 0 := by
  simp [HalvingFamily.matrix]

theorem isLetter_holds : (HalvingFamily.recurrence 2 1).IsLetter (3, 0) := ⟨by norm_num, rfl⟩

theorem isLetter_fails : ¬ (HalvingFamily.coupled 1 1 1 0 2 1).IsLetter (3, 0) :=
  fun h => absurd h.2 (by norm_num)

/-- The constant lap `x = y = 1` of the coupled map: `4 · 1 = 1 + 1 + 2` and `2 · 1 = 1 + 0 + 1`. -/
theorem isLapWord_holds :
    (HalvingFamily.coupled 1 1 1 0 2 1).IsLapWord 1 (fun _ : Fin 1 => (2, 1)) :=
  ⟨fun _ => 1, fun _ => 1, fun _ => ⟨odd_one, odd_one⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- `2 x = 2 x + x + 1` has no solution in natural numbers. -/
theorem isLapWord_fails :
    ¬ (HalvingFamily.recurrence 2 1).IsLapWord 1 (fun _ : Fin 1 => (1, 0)) := by
  rintro ⟨x, -, h⟩
  have h0 := (h 0).2
  rw [Subsingleton.elim ((0 : Fin 1) + 1) 0, Subsingleton.elim ((0 : Fin 1) - 1) 0] at h0
  simp only [pow_one] at h0
  omega

theorem realizable_holds :
    (HalvingFamily.recurrence 2 1).Realizable (fun _ : Fin 1 => (2, 0)) :=
  ⟨1, odd_one, isLapWord_recurrence⟩

theorem realizable_fails :
    ¬ (HalvingFamily.recurrence 2 1).Realizable (fun _ : Fin 1 => (1, 0)) := by
  rintro ⟨N, hN, x, -, h⟩
  have h0 := (h 0).2
  have hpos := hN.pos
  rw [Subsingleton.elim ((0 : Fin 1) + 1) 0, Subsingleton.elim ((0 : Fin 1) - 1) 0] at h0
  simp only [pow_one] at h0
  omega

theorem letterMatrix_holds : letterMatrix (1, 2) 1 1 = 1 / 4 := by
  norm_num [letterMatrix, diagMat]

theorem letterMatrix_fails : letterMatrix (1, 2) 0 0 ≠ 1 / 4 := by
  norm_num [letterMatrix, diagMat]

/-- `2^{w-v}` for `(w, v) = (3, 1)`. -/
theorem ratio_holds : ratio (3, 1) = 4 := by norm_num [ratio]

theorem ratio_fails : ratio (3, 1) ≠ 1 / 4 := by norm_num [ratio]

/-- Time order runs from right to left: the second letter stands on the left. With
`M = [[1, 0], [1, 0]]` the lower left entry of `D_2 M D_1 M` is `2^-1 · 2^-1`, the lower entry of the
last letter times the upper entry of the first one. -/
theorem wordMatrix_holds : wordMatrix !![1, 0; 1, 0] ![(1, 3), (2, 1)] 1 0 = 1 / 4 := by
  norm_num [wordMatrix, letterMatrix, diagMat, List.ofFn_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product in the opposite order, `D_1 M D_2 M`, would have the entry `2^-3 · 2^-2` there. -/
theorem wordMatrix_fails : wordMatrix !![1, 0; 1, 0] ![(1, 3), (2, 1)] 1 0 ≠ 1 / 32 := by
  rw [wordMatrix_holds]; norm_num

theorem totalHalvings_holds : totalHalvings ![(1, 2), (3, 0)] = 6 := by
  simp [totalHalvings, Fin.sum_univ_two]

theorem totalHalvings_fails : totalHalvings ![(1, 2), (3, 0)] ≠ 4 := by
  simp [totalHalvings, Fin.sum_univ_two]

/-! ### Rates, for `M` the identity matrix -/

/-- For `M = 1` the rate of the letter `(w, v)` is `log₂ max(2^-w, 2^-v)`. -/
theorem letterRate_one (w v : ℕ) : letterRate 1 (w, v) = -(min w v : ℕ) := by
  rw [letterRate, mul_one, letterMatrix, specRadius_diagMat _ _ (by positivity) (by positivity)]
  have h : max ((1 / 2 : ℝ) ^ w) ((1 / 2) ^ v) = (2 : ℝ) ^ (-((min w v : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    rcases le_total w v with h | h
    · rw [min_eq_left h, max_eq_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)]
      norm_num
    · rw [min_eq_right h, max_eq_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)]
      norm_num
  rw [h, Real.logb_rpow (by norm_num) (by norm_num)]

theorem letterRate_holds : letterRate 1 (1, 2) = -1 := by rw [letterRate_one]; norm_num

theorem letterRate_fails : letterRate 1 (1, 2) ≠ -2 := by rw [letterRate_holds]; norm_num

/-- The pair rate for the identity matrix is half the letter rate of the sum of the letters. -/
theorem pairRate_one (k l : ℕ × ℕ) :
    pairRate 1 k l = 1 / 2 * letterRate 1 (k.1 + l.1, k.2 + l.2) := by
  have h : letterMatrix k * letterMatrix l = letterMatrix (k.1 + l.1, k.2 + l.2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [letterMatrix, diagMat, pow_add]
  rw [pairRate, letterRate, mul_one, mul_one, mul_one, h]

/-- `ρ(diag(1/2, 1/4) diag(1/4, 1/2)) = 1/8`. -/
theorem pairRate_holds : pairRate 1 (1, 2) (2, 1) = -(3 / 2) := by
  rw [pairRate_one, letterRate_one]; norm_num

/-- The rate of the pair is not the mean `-1` of the two letter rates. -/
theorem pairRate_fails : pairRate 1 (1, 2) (2, 1) ≠ -1 := by rw [pairRate_holds]; norm_num

theorem isFrequencyVector_holds : IsFrequencyVector {(1, 2), (2, 1)} fun _ => 1 / 2 :=
  ⟨fun _ _ => by norm_num, by simp⟩

theorem isFrequencyVector_fails : ¬ IsFrequencyVector {(1, 2), (2, 1)} fun _ => 1 :=
  fun h => by have := h.2; norm_num at this

theorem isRanking_holds : IsRanking {(1, 2), (2, 1)} [(1, 2), (2, 1)] :=
  ⟨by decide, by decide, by simp [ratio]; norm_num⟩

theorem isRanking_fails : ¬ IsRanking {(1, 2), (2, 1)} [(2, 1), (1, 2)] := by
  rintro ⟨-, -, h⟩
  simp [ratio] at h
  norm_num at h

theorem meanRate_holds : meanRate 1 {(1, 2), (3, 3)} (fun _ => 1 / 2) = -2 := by
  rw [meanRate, Finset.sum_pair (by decide), letterRate_one, letterRate_one]; norm_num

theorem meanRate_fails : meanRate 1 {(1, 2), (3, 3)} (fun _ => 1 / 2) ≠ -4 := by
  rw [meanRate_holds]; norm_num

/-- With two letters of weight `1/2`, the quantile is the first letter up to `1/2` and the second
letter after it. -/
theorem quantile_two (k l : ℕ × ℕ) (u : ℝ) (hu : u ≤ 1) :
    quantile (fun _ => 1 / 2) [k, l] u = if u ≤ 1 / 2 then k else l := by
  unfold quantile
  split_ifs with h
  · have h0 : sInf {i : ℕ | u ≤ (([k, l].take (i + 1)).map fun _ => (((1 / 2 : ℚ)) : ℝ)).sum} = 0 :=
      Nat.sInf_eq_zero.2 (Or.inl (by simp; linarith))
    rw [h0]; rfl
  · have hne : (1 : ℕ) ∈
        {i : ℕ | u ≤ (([k, l].take (i + 1)).map fun _ => (((1 / 2 : ℚ)) : ℝ)).sum} := by
      simp; linarith
    have h1 : sInf {i : ℕ | u ≤ (([k, l].take (i + 1)).map fun _ => (((1 / 2 : ℚ)) : ℝ)).sum} = 1 := by
      apply le_antisymm (Nat.sInf_le hne)
      apply Nat.one_le_iff_ne_zero.2
      intro h0
      have := Nat.sInf_mem ⟨1, hne⟩
      rw [h0] at this
      simp at this
      exact h (by linarith)
    rw [h1]; rfl

/-- The cumulative weight reaches `1/2` at the first letter. -/
theorem quantile_holds : quantile (fun _ => 1 / 2) [(1, 2), (2, 1)] (1 / 2) = (1, 2) := by
  rw [quantile_two _ _ _ (by norm_num), ite_eq_left le_rfl]

theorem quantile_fails : quantile (fun _ => 1 / 2) [(1, 2), (2, 1)] (3 / 4) ≠ (1, 2) := by
  rw [quantile_two _ _ _ (by norm_num), ite_eq_right (by norm_num)]; decide

/-- `M(μ)` pairs the letters in opposite order: with two letters of weight `1/2` it is the rate of the
mixed pair. -/
theorem upperRate_holds : upperRate 1 (fun _ => 1 / 2) [(1, 2), (2, 1)] = -(3 / 2) := by
  have h : ∀ᵐ u : ℝ, u ∈ Set.uIoc (0 : ℝ) 1 →
      pairRate 1 (quantile (fun _ => 1 / 2) [(1, 2), (2, 1)] u)
        (quantile (fun _ => 1 / 2) [(1, 2), (2, 1)] (1 - u)) = -(3 / 2) := by
    have hne : ∀ᵐ u : ℝ, u ≠ 1 / 2 := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [quantile_two _ _ _ hmem.2, quantile_two _ _ _ (by linarith [hmem.1])]
    rcases lt_or_gt_of_ne hu with h1 | h1
    · rw [ite_eq_left h1.le, ite_eq_right (by linarith), pairRate_holds]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), pairRate_one, letterRate_one]; norm_num
  rw [upperRate, intervalIntegral.integral_congr_ae h]
  simp

/-- `M(μ)` is not the mean `m(μ) = -1` of the letter rates. -/
theorem upperRate_fails : upperRate 1 (fun _ => 1 / 2) [(1, 2), (2, 1)] ≠ -1 := by
  rw [upperRate_holds]; norm_num

/-- For the identity matrix the product of a constant word is a power of the matrix of its letter. -/
theorem wordMatrix_const (L : ℕ) : wordMatrix 1 (fun _ : Fin L => (1, 1)) = letterMatrix (L, L) := by
  have h : ∀ n : ℕ, letterMatrix (1, 1) ^ n = letterMatrix (n, n) := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [letterMatrix, diagMat]
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [letterMatrix, diagMat, pow_succ]
  simp only [wordMatrix, mul_one, List.ofFn_const, List.reverse_replicate, List.prod_replicate, h]

/-- For `M = 1` a constant word in the letter `(1, 1)` has the rate `-1` of that letter. -/
theorem wordRate_const (L : ℕ) (hL : 0 < L) : wordRate 1 (fun _ : Fin L => (1, 1)) = -1 := by
  have h := letterRate_one L L
  rw [letterRate, mul_one, min_self] at h
  have hL' : (L : ℝ) ≠ 0 := by positivity
  rw [wordRate, wordMatrix_const, h]
  field_simp

theorem wordRate_holds : wordRate 1 (fun _ : Fin 3 => (1, 1)) = -1 := wordRate_const 3 (by norm_num)

theorem wordRate_fails : wordRate 1 (fun _ : Fin 3 => (1, 1)) ≠ -3 := by
  rw [wordRate_holds]; norm_num

theorem hasFrequencies_holds :
    HasFrequencies {(1, 2), (2, 1)} (fun _ => 1 / 2) ![(2, 1), (1, 2)] := by
  refine ⟨by decide, fun k hk => ?_⟩
  fin_cases hk <;> norm_num [Finset.filter, Fin.univ_succ] <;> rfl

theorem hasFrequencies_fails :
    ¬ HasFrequencies {(1, 2), (2, 1)} (fun _ => 1 / 2) ![(1, 2), (1, 2)] := by
  rintro ⟨-, h⟩
  have := h (2, 1) (by decide)
  rw [show (Finset.univ.filter fun i : Fin 2 => ![((1 : ℕ), (2 : ℕ)), (1, 2)] i = (2, 1)) = ∅ by
    decide] at this
  norm_num at this

theorem isAdmissible_holds : IsAdmissible {(1, 2), (2, 1)} (fun _ => 1 / 2) 4 :=
  fun _ _ => ⟨2, by norm_num⟩

theorem isAdmissible_fails : ¬ IsAdmissible {(1, 2), (2, 1)} (fun _ => 1 / 2) 3 := by
  intro h
  obtain ⟨m, hm⟩ := h (1, 2) (by decide)
  have h3 : ((3 : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) := by push_cast; push_cast at hm; linarith
  have : 3 = 2 * m := by exact_mod_cast h3
  omega

/-- A word all of whose letters are `(1, 1)` is the constant word. -/
theorem eq_const {L : ℕ} (w : Fin L → ℕ × ℕ) (h : HasFrequencies {(1, 1)} (fun _ => 1) w) :
    w = fun _ => (1, 1) :=
  funext fun i => Finset.mem_singleton.1 (h.1 i)

/-- With the single letter `(1, 1)` every rate is `-1`, so `-1` is a limit of rates. -/
theorem rateLimits_holds : (-1 : ℝ) ∈ rateLimits 1 {(1, 1)} fun _ => 1 := by
  refine ⟨fun j => j + 1, fun j _ => (1, 1), fun j => ⟨fun _ => by simp, fun k hk => ?_⟩,
    tendsto_add_atTop_nat 1, ?_⟩
  · rw [Finset.mem_singleton.1 hk]; simp
  · simp only [wordRate_const _ (Nat.succ_pos _)]
    exact tendsto_const_nhds

theorem rateLimits_fails : (0 : ℝ) ∉ rateLimits 1 {(1, 1)} fun _ => 1 := by
  rintro ⟨L, w, hw, hL, h⟩
  have h1 : ∀ᶠ j in atTop, wordRate 1 (w j) = -1 := by
    filter_upwards [hL.eventually_gt_atTop 0] with j hj
    rw [eq_const _ (hw j), wordRate_const _ hj]
  have h2 := tendsto_nhds_unique h ((tendsto_congr' h1).2 tendsto_const_nhds)
  norm_num at h2

/-! ### Cycles of the recurrence -/

/-- `4 = 2² · 1`. -/
theorem oddPart_four : oddPart 4 = 1 ∧ padicValNat 2 4 = 2 := by
  have h : padicValNat 2 4 = 2 := by
    rw [show 4 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  exact ⟨by simp [oddPart, h], h⟩

/-- `x = 1` is a cycle of length `1` of `x_{n+1} = odd(2 x_n + x_{n-1} + 1)`, since
`2 + 1 + 1 = 4`. -/
theorem isCycle_holds : IsCycle 2 1 1 fun _ : Fin 1 => 1 :=
  fun _ => ⟨odd_one, oddPart_four.1.symm⟩

/-- A cycle consists of odd integers. -/
theorem isCycle_fails : ¬ IsCycle 2 1 1 fun _ : Fin 1 => 2 :=
  fun h => absurd (h 0).1 (by decide)

theorem cycleHalvings_holds : cycleHalvings 2 1 1 (fun _ : Fin 1 => 1) = 2 := by
  simp [cycleHalvings, oddPart_four.2]

theorem cycleHalvings_fails : cycleHalvings 2 1 1 (fun _ : Fin 1 => 1) ≠ 1 := by
  rw [cycleHalvings_holds]; norm_num

/-- The rate of the letter `k` in the recurrence with `a = 2`, `b = 1`, for `k = 1` and `k = 2`. -/
theorem letterRate_signs :
    0 < letterRate (HalvingFamily.recurrence 2 1).matrix (1, 0) ∧
      letterRate (HalvingFamily.recurrence 2 1).matrix (2, 0) < 0 := by
  have hnn : ∀ k : ℕ, ∀ i j, 0 ≤ (letterMatrix (k, 0) * (HalvingFamily.recurrence 2 1).matrix) i j := by
    intro k i j
    fin_cases i <;> fin_cases j <;>
      simp [letterMatrix, diagMat, HalvingFamily.matrix, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · apply Real.logb_pos (by norm_num)
    rw [specRadius_eq _ (hnn 1)]
    have h1 : (letterMatrix (1, 0) * (HalvingFamily.recurrence 2 1).matrix).trace = 1 := by
      simp [letterMatrix, diagMat, HalvingFamily.matrix, Matrix.trace_fin_two]
    have h2 : (letterMatrix (1, 0) * (HalvingFamily.recurrence 2 1).matrix).det = -(1 / 2) := by
      simp [letterMatrix, diagMat, HalvingFamily.matrix, Matrix.det_fin_two]
    rw [h1, h2]
    have : (1 : ℝ) < √(1 ^ 2 - 4 * -(1 / 2)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have h1 : (letterMatrix (2, 0) * (HalvingFamily.recurrence 2 1).matrix).trace = 1 / 2 := by
      norm_num [letterMatrix, diagMat, HalvingFamily.matrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.trace_fin_two]
    have h2 : (letterMatrix (2, 0) * (HalvingFamily.recurrence 2 1).matrix).det = -(1 / 4) := by
      norm_num [letterMatrix, diagMat, HalvingFamily.matrix, Matrix.det_fin_two]
    have hs := Real.sqrt_nonneg ((1 / 2 : ℝ) ^ 2 - 4 * -(1 / 4))
    have hs' : √((1 / 2 : ℝ) ^ 2 - 4 * -(1 / 4)) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    apply Real.logb_neg (by norm_num)
    · rw [specRadius_eq _ (hnn 2), h1, h2]; linarith
    · rw [specRadius_eq _ (hnn 2), h1, h2]; linarith

/-- For `a = 2`, `b = 1` the integer part of `log₂ 3` is `1`, so the floor lies strictly between `1`
and `2`. -/
theorem halvingFloor_holds : 1 < halvingFloor 2 1 ∧ halvingFloor 2 1 < 2 := by
  have hj : ⌊Real.logb 2 (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ))⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (Real.logb_nonneg (by norm_num) (by norm_num))]
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  obtain ⟨h1, h2⟩ := letterRate_signs
  unfold halvingFloor
  simp only [hj]
  set r₁ := letterRate (HalvingFamily.recurrence 2 1).matrix (1, 0)
  have h2' : letterRate (HalvingFamily.recurrence 2 1).matrix (1 + 1, 0) < 0 := h2
  set r₂ := letterRate (HalvingFamily.recurrence 2 1).matrix (1 + 1, 0)
  have hd : 0 < r₁ - r₂ := by linarith
  constructor
  · have : 0 < r₁ / (r₁ - r₂) := div_pos h1 hd
    push_cast; linarith
  · have : r₁ / (r₁ - r₂) < 1 := (div_lt_one hd).2 (by linarith)
    push_cast; linarith

theorem halvingFloor_fails : halvingFloor 2 1 ≠ 2 := halvingFloor_holds.2.ne

end SignDetDecidesCyclicOrderMaximizesSpectral.Sanity
