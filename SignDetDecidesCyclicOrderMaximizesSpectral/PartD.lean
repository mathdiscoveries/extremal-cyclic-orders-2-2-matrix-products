/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.PartC

/-!
# Part D: the sharp floor for the recurrence

Here `a, b ≥ 1` are integers with `a + b` odd, `M = [[a, b], [1, 0]]`, `D_k = diag(2^-k, 1)` and
`r_k = log₂ ρ(D_k M)`. The file proves the explicit formula for `r_k`, the convexity of `r_k` in the natural
number `k`, that `r_k > 0` if `2^k < a + b` and `r_k < 0` if `2^k > a + b`, and `2^j < a + b < 2^{j+1}` for
`j = ⌊log₂(a + b)⌋`. With the lower bound of Part C this gives
`S/L > θ(a, b)` for every cycle of positive odd integers and every positive odd `c`; the words of constant
blocks of Part C give cycles with `S/L` below any larger number.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

section Rate

variable {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)

/-- `ρ(D_k M)` for the recurrence. -/
noncomputable def rad (a b k : ℕ) : ℝ :=
  specRadius (letterMatrix (k, 0) * (HalvingFamily.recurrence a b).matrix)

theorem recurrence_letter (a b k : ℕ) : letterMatrix (k, 0) * (HalvingFamily.recurrence a b).matrix =
    !![(1 / 2) ^ k * (a : ℝ), (1 / 2) ^ k * (b : ℝ); 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, letterMatrix, diagMat_mul_zero, diagMat_mul_one] <;>
    simp [HalvingFamily.matrix]

theorem rad_eq (a b k : ℕ) :
    rad a b k = (1 / 2) ^ k * (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) / 2 := by
  have hq : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hnn : ∀ i j, 0 ≤ (!![(1 / 2) ^ k * (a : ℝ), (1 / 2) ^ k * (b : ℝ); 1, 0] :
      Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp
  rw [rad, recurrence_letter, specRadius_eq _ hnn, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  have h1 : ((1 / 2) ^ k * (a : ℝ) + 0) ^ 2 - 4 * ((1 / 2) ^ k * (a : ℝ) * 0 - (1 / 2) ^ k * (b : ℝ) * 1) =
      ((1 / 2) ^ k) ^ 2 * ((a : ℝ) ^ 2 + 4 * b * 2 ^ k) := by
    have h2 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-4 * (1 / 2) ^ k * (b : ℝ)) * h2
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]
  ring

include ha in
theorem rad_pos (k : ℕ) : 0 < rad a b k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [rad_eq]; positivity

theorem rad_root (a b k : ℕ) : rad a b k ^ 2 = (1 / 2) ^ k * (a * rad a b k + b) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (a : ℝ) ^ 2 + 4 * b * 2 ^ k by positivity)
  have h2 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [rad_eq]
  linear_combination (((1 : ℝ) / 2) ^ k) ^ 2 / 4 * hs + ((1 / 2) ^ k * (b : ℝ)) * h2

include ha in
theorem letterRate_eq (k : ℕ) : letterRate (HalvingFamily.recurrence a b).matrix (k, 0) =
    Real.logb 2 (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) - k - 1 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hpos : (0 : ℝ) < a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k) := by positivity
  show Real.logb 2 (rad a b k) = _
  rw [rad_eq, Real.logb_div (by positivity) (by norm_num), Real.logb_mul (by positivity) hpos.ne',
    Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  ring

include ha hb

/-- The convexity of `k ↦ r_k` at natural numbers, from the equation `ρ_k² = 2^-k (a ρ_k + b)`. -/
theorem rad_sq_le (k : ℕ) : rad a b (k + 1) ^ 2 ≤ rad a b k * rad a b (k + 2) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx := rad_pos (b := b) ha k
  have hy := rad_pos (b := b) ha (k + 2)
  have hz := rad_pos (b := b) ha (k + 1)
  have ex := rad_root a b k
  have ey := rad_root a b (k + 2)
  have ez := rad_root a b (k + 1)
  set x := rad a b k
  set y := rad a b (k + 2)
  set z := rad a b (k + 1)
  set q : ℝ := (1 / 2) ^ (k + 1) with hq
  have hq0 : 0 < q := by positivity
  have e0 : ((1 : ℝ) / 2) ^ k = 2 * q := by rw [hq, pow_succ]; ring
  have e2 : ((1 : ℝ) / 2) ^ (k + 2) = q / 2 := by rw [hq, pow_succ, pow_succ]; ring
  rw [e0] at ex
  rw [e2] at ey
  have hxy : 0 < x * y := mul_pos hx hy
  set g := √(x * y) with hg
  have hg0 : 0 < g := Real.sqrt_pos.2 hxy
  have hgg : g ^ 2 = x * y := Real.sq_sqrt hxy.le
  have h1 : (q * (a * g + b)) ^ 2 ≤ (g ^ 2) ^ 2 := by
    have h2 : (g ^ 2) ^ 2 = q ^ 2 * ((a * x + b) * (a * y + b)) := by
      rw [hgg, mul_pow, ex, ey]; ring
    rw [h2, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg q)
    have h3 : 2 * g ≤ x + y := by
      have : (2 * g) ^ 2 ≤ (x + y) ^ 2 := by rw [mul_pow, hgg]; nlinarith [sq_nonneg (x - y)]
      exact le_of_sq_le_sq this (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos ha' hb').le
    have h5 : (a * g + b) ^ 2 = a ^ 2 * (x * y) + a * b * (2 * g) + b ^ 2 := by rw [← hgg]; ring
    rw [h5]; nlinarith
  have h6 : q * (a * g + b) ≤ g ^ 2 := le_of_sq_le_sq h1 (by positivity)
  have h7 : z ≤ g := by
    by_contra hc
    push Not at hc
    have h8 : q * a < z := by
      have : q * a * z < z * z := by nlinarith [mul_pos hq0 hb']
      exact lt_of_mul_lt_mul_right this hz.le
    nlinarith [mul_pos (sub_pos.2 hc) hg0, mul_pos (sub_pos.2 hc) (sub_pos.2 h8)]
  rw [← hgg]
  exact pow_le_pow_left₀ hz.le h7 2

theorem rate_convex (k : ℕ) :
    2 * letterRate (HalvingFamily.recurrence a b).matrix (k + 1, 0) ≤
      letterRate (HalvingFamily.recurrence a b).matrix (k, 0) +
        letterRate (HalvingFamily.recurrence a b).matrix (k + 2, 0) := by
  have hx := rad_pos (b := b) ha k
  have hy := rad_pos (b := b) ha (k + 2)
  have hz := rad_pos (b := b) ha (k + 1)
  show 2 * Real.logb 2 (rad a b (k + 1)) ≤ Real.logb 2 (rad a b k) + Real.logb 2 (rad a b (k + 2))
  rw [← Real.logb_mul hx.ne' hy.ne', ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (rad_sq_le ha hb k)

omit ha hb in
/-- A convex sequence lies on or above each of its secants through consecutive points. -/
theorem secant_le (r : ℕ → ℝ) (h : ∀ k, 2 * r (k + 1) ≤ r k + r (k + 2)) (j k : ℕ) :
    r j + ((k : ℝ) - j) * (r (j + 1) - r j) ≤ r k := by
  have hd : Monotone fun k => r (k + 1) - r k := monotone_nat_of_le_succ fun k => by
    show r (k + 1) - r k ≤ r (k + 2) - r (k + 1)
    linarith [h k]
  rcases le_total j k with hjk | hjk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 : r (j + 1) - r j ≤ r (j + m + 1) - r (j + m) := hd (by omega)
      push_cast at h1 ⊢
      rw [← add_assoc j m 1]
      linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have key : ∀ i ≤ m, r (k + i) - r k ≤ i * (r (k + m + 1) - r (k + m)) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : r (k + i + 1) - r (k + i) ≤ r (k + m + 1) - r (k + m) := hd (by omega)
        push_cast
        rw [← add_assoc k i 1]
        linarith
    have h3 := key m le_rfl
    push_cast
    linarith

/-- The sign of `r_k` on the two sides of `2^k = a + b`. -/
theorem rate_sign (k : ℕ) :
    ((2 : ℝ) ^ k < a + b → 0 < letterRate (HalvingFamily.recurrence a b).matrix (k, 0)) ∧
      ((a : ℝ) + b < 2 ^ k → letterRate (HalvingFamily.recurrence a b).matrix (k, 0) < 0) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hz := rad_pos (b := b) ha k
  have ez := rad_root a b k
  have h2 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  show (_ → 0 < Real.logb 2 (rad a b k)) ∧ (_ → Real.logb 2 (rad a b k) < 0)
  set z := rad a b k
  set q : ℝ := (1 / 2) ^ k
  have hq0 : 0 < q := by positivity
  constructor
  · intro h
    apply Real.logb_pos (by norm_num)
    have h3 : 1 < q * (a + b) := by rw [← h2]; exact mul_lt_mul_of_pos_left h hq0
    by_contra hc
    push Not at hc
    have h4 : z * (q * (a + b)) ≤ z ^ 2 := by
      rw [ez]
      nlinarith [mul_nonneg (mul_pos hq0 hb').le (sub_nonneg.2 hc)]
    nlinarith
  · intro h
    apply Real.logb_neg (by norm_num) hz
    have h3 : q * (a + b) < 1 := by rw [← h2]; exact mul_lt_mul_of_pos_left h hq0
    by_contra hc
    push Not at hc
    have h4 : z ^ 2 ≤ z * (q * (a + b)) := by
      rw [ez]
      nlinarith [mul_nonneg (mul_pos hq0 hb').le (sub_nonneg.2 hc)]
    nlinarith

end Rate

/-- Section 8: `a + b` is not a power of `2`. -/
theorem floor_spec {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)) :
    1 ≤ ⌊Real.logb 2 ((a : ℝ) + b)⌋₊ ∧ (2 : ℝ) ^ ⌊Real.logb 2 ((a : ℝ) + b)⌋₊ < a + b ∧
      (a : ℝ) + b < 2 ^ (⌊Real.logb 2 ((a : ℝ) + b)⌋₊ + 1) := by
  have h3 : 3 ≤ a + b := by
    obtain ⟨m, hm⟩ := hab
    omega
  have h3' : (3 : ℝ) ≤ a + b := by exact_mod_cast h3
  have hpos : (0 : ℝ) < a + b := by linarith
  have h1 : (1 : ℝ) ≤ Real.logb 2 ((a : ℝ) + b) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_one]; linarith
  set j := ⌊Real.logb 2 ((a : ℝ) + b)⌋₊ with hj
  have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast h1)
  have h4 : (2 : ℝ) ^ j ≤ a + b := by
    have := Nat.floor_le (show 0 ≤ Real.logb 2 ((a : ℝ) + b) by linarith)
    rwa [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast] at this
  have h5 : (a : ℝ) + b < 2 ^ (j + 1) := by
    have := Nat.lt_floor_add_one (Real.logb 2 ((a : ℝ) + b))
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos] at this
    have e : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
    rwa [← hj, e, Real.rpow_natCast] at this
  refine ⟨hj1, lt_of_le_of_ne h4 fun h => ?_, h5⟩
  have h6 : 2 ^ j = a + b := by exact_mod_cast h
  rw [← h6] at hab
  exact Nat.not_odd_iff_even.2 ((Nat.even_pow).2 ⟨even_two, by omega⟩) hab

theorem recurrence_det (a b : ℕ) : (HalvingFamily.recurrence a b).matrix.det = -b := by
  simp [HalvingFamily.matrix, Matrix.det_fin_two]

theorem partD (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)) :
    (∀ k : ℕ, letterRate (HalvingFamily.recurrence a b).matrix (k, 0) =
      Real.logb 2 (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) - k - 1) ∧
    (∀ c : ℕ, Odd c → ∀ (L : ℕ) [NeZero L] (x : Fin L → ℕ), IsCycle a b c x →
      halvingFloor a b < (cycleHalvings a b c x : ℝ) / L) ∧
    ∀ θ' : ℝ, halvingFloor a b < θ' →
      ∃ c : ℕ, Odd c ∧ ∃ (L : ℕ) (_ : NeZero L) (x : Fin L → ℕ), IsCycle a b c x ∧
        (cycleHalvings a b c x : ℝ) / L < θ' := by
  have hF : (HalvingFamily.recurrence a b).IsValid := ⟨ha, hb, hab⟩
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hdet : (HalvingFamily.recurrence a b).matrix.det < 0 := by rw [recurrence_det]; linarith
  obtain ⟨hj1, hj2, hj3⟩ := floor_spec ha hb hab
  have hθ : halvingFloor a b = (⌊Real.logb 2 ((a : ℝ) + b)⌋₊ : ℝ) +
      letterRate (HalvingFamily.recurrence a b).matrix (⌊Real.logb 2 ((a : ℝ) + b)⌋₊, 0) /
        (letterRate (HalvingFamily.recurrence a b).matrix (⌊Real.logb 2 ((a : ℝ) + b)⌋₊, 0) -
          letterRate (HalvingFamily.recurrence a b).matrix (⌊Real.logb 2 ((a : ℝ) + b)⌋₊ + 1, 0)) := rfl
  set j := ⌊Real.logb 2 ((a : ℝ) + b)⌋₊
  set r : ℕ → ℝ := fun k => letterRate (HalvingFamily.recurrence a b).matrix (k, 0) with hr
  have hrj : 0 < r j := (rate_sign ha hb j).1 hj2
  have hrj1 : r (j + 1) < 0 := (rate_sign ha hb (j + 1)).2 hj3
  have hd : 0 < r j - r (j + 1) := by linarith
  change halvingFloor a b = (j : ℝ) + r j / (r j - r (j + 1)) at hθ
  have hlog : ∀ k, logLetter (HalvingFamily.recurrence a b).matrix (k, 0) = Real.log 2 * r k := by
    intro k
    simp only [hr, logLetter, letterRate, Real.logb]
    have h2 := log_two_pos.ne'
    field_simp
  refine ⟨letterRate_eq ha, ?_, ?_⟩
  · intro c hc L _ x hx
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    let w : Fin L → ℕ × ℕ := fun i => (padicValNat 2 (a * x i + b * x (i - 1) + c), 0)
    have hlap := (recurrence_lap_iff a b c ha L x (fun i => (hx i).1) fun i => (w i).1).2
      ⟨hx, fun i => rfl⟩
    have hword : (HalvingFamily.recurrence a b).IsLapWord c w :=
      ⟨x, fun i => (hx i).1, fun i => ⟨rfl, hlap i⟩⟩
    have hlet := lap_letters _ hF c hc L w hword
    have hneg := (realizable_iff_logRad hF hlet).1.1 ⟨c, hc, hword⟩
    have hlow := (log_cyclic_of_det_neg hM (s := fun i => (1 / 2) ^ (w i).1)
      (t := fun i => (1 / 2) ^ (w i).2) (fun i => by positivity) (fun i => by positivity)
      Fin.revPerm hdet).1
    rw [← wordMatrix_eq_cyclic] at hlow
    have h1 : ∑ i, logLetter (HalvingFamily.recurrence a b).matrix (w i) < 0 := lt_of_le_of_lt hlow hneg
    have h2 : ∑ i, r (w i).1 < 0 := by
      have e : ∑ i, logLetter (HalvingFamily.recurrence a b).matrix (w i) =
          Real.log 2 * ∑ i, r (w i).1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hlog _
      rw [e] at h1
      exact neg_of_mul_neg_right h1 log_two_pos.le
    have h3 : ∑ i, (r j + (((w i).1 : ℝ) - j) * (r (j + 1) - r j)) ≤ ∑ i, r (w i).1 :=
      Finset.sum_le_sum fun i _ => secant_le r (rate_convex ha hb) j _
    have h4 : ∑ i, ((w i).1 : ℝ) = cycleHalvings a b c x := by
      rw [cycleHalvings]; push_cast; rfl
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, h4, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h3
    rw [hθ, lt_div_iff₀ hL, add_mul, div_mul_eq_mul_div, ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
    linarith
  · intro θ' hθ'
    rw [hθ] at hθ'
    have ht0 : 0 < r j / (r j - r (j + 1)) := div_pos hrj hd
    have ht1 : r j / (r j - r (j + 1)) < 1 := by rw [div_lt_one hd]; linarith
    obtain ⟨t, h1, h2⟩ := exists_rat_btwn (show r j / (r j - r (j + 1)) < min 1 (θ' - j) from
      lt_min ht1 (by linarith))
    have ht : (0 : ℝ) < t := ht0.trans h1
    have ht' : (t : ℝ) < 1 := h2.trans_le (min_le_left _ _)
    have ht3 : (t : ℝ) < θ' - j := h2.trans_le (min_le_right _ _)
    let K : Finset (ℕ × ℕ) := {(j, 0), (j + 1, 0)}
    let μ : ℕ × ℕ → ℚ := fun k => if k = (j, 0) then 1 - t else t
    have hne : ((j, 0) : ℕ × ℕ) ≠ (j + 1, 0) := by simp
    have hμ0 : μ (j, 0) = 1 - t := by simp [μ]
    have hμ1 : μ (j + 1, 0) = t := by simp [μ]
    have hμ : IsFrequencyVector K μ := by
      have h3 : (0 : ℚ) < t := by exact_mod_cast ht
      have h4 : (t : ℚ) < 1 := by exact_mod_cast ht'
      constructor
      · intro k hk
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · rw [hμ0]; linarith
        · rw [hμ1]; exact h3
      · rw [Finset.sum_pair hne, hμ0, hμ1]; ring
    have hK : ∀ k ∈ K, (HalvingFamily.recurrence a b).IsLetter k := by
      intro k hk
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨hj1, rfl⟩
      · exact ⟨by simp, rfl⟩
    have hmean : meanRate (HalvingFamily.recurrence a b).matrix K μ < 0 := by
      rw [meanRate, Finset.sum_pair hne, hμ0, hμ1]
      change ((1 - t : ℚ) : ℝ) * r j + (t : ℝ) * r (j + 1) < 0
      rw [div_lt_iff₀ hd] at h1
      push_cast
      linarith
    obtain ⟨C, hC, hex⟩ := exists_word_of_mean hM K hμ
    obtain ⟨n, hn⟩ := exists_nat_gt
      (C / (Real.log 2 * -meanRate (HalvingFamily.recurrence a b).matrix K μ))
    rw [div_lt_iff₀ (mul_pos log_two_pos (neg_pos.2 hmean))] at hn
    have hq : 0 < ∏ k ∈ K, (μ k).den := Finset.prod_pos fun k _ => (μ k).den_pos
    set L := (n + 1) * ∏ k ∈ K, (μ k).den
    have hL0 : 0 < L := Nat.mul_pos (Nat.succ_pos _) hq
    have inst : NeZero L := ⟨hL0.ne'⟩
    obtain ⟨w, hw, hZ⟩ := hex L (admissible_mul hμ _)
    have hnL : (n : ℝ) ≤ L := by
      exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hq)
    have hneg : logRad (HalvingFamily.recurrence a b).matrix w < 0 := by
      have h5 := mul_le_mul_of_nonneg_right hnL (mul_pos log_two_pos (neg_pos.2 hmean)).le
      linarith [(abs_le.1 hZ).2]
    obtain ⟨N, hN, x, hx, hlap⟩ := (realizable_iff_logRad hF fun i => hK _ (hw.1 i)).1.2 hneg
    obtain ⟨hcyc, hval⟩ := (recurrence_lap_iff a b N ha L x hx fun i => (w i).1).1 fun i => (hlap i).2
    refine ⟨N, hN, L, inst, x, hcyc, ?_⟩
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
    have hS : (cycleHalvings a b N x : ℝ) = L * (j + t) := by
      have h6 := hw.sum fun k => (k.1 : ℝ)
      rw [Finset.sum_pair hne, hμ0, hμ1] at h6
      rw [cycleHalvings]
      push_cast
      rw [← Finset.sum_congr rfl fun i _ => congrArg (Nat.cast (R := ℝ)) (hval i), h6]
      push_cast
      ring
    rw [hS, mul_div_cancel_left₀ _ hLr.ne']
    linarith

end SignDetDecidesCyclicOrderMaximizesSpectral
