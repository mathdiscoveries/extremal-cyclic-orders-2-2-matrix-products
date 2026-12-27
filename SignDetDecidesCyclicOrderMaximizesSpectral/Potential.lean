/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import SignDetDecidesCyclicOrderMaximizesSpectral.OneLetter

/-!
# The variational formula and the four-point inequality

`M` is a 2 by 2 matrix with positive entries. For `p, q` in the open interval `(0, 1)` the number
`pot M p q` is the infimum over real `x, y` of `ln (α + β e^y + γ e^x + δ e^{x+y}) - p x - q y`. It takes
the place of the supremum `E(p, q) + (η(p) + η(q)) / 2` of Section 2 of the written proof. It is written in
the dual form; that the two numbers agree is neither used nor proved here.

* `pot_four_point_neg`, `pot_four_point_pos`: for `p ≤ p'` and `q ≤ q'` in `(0, 1)`,
  `pot p q + pot p' q'` is at most `pot p q' + pot p' q` if `det M < 0`, and at least that if `det M > 0`.
* `value_le_log`, `exists_value_eq_log`: for `n ≥ 1` factors `A_k = diag(s_k, t_k) M` with positive
  `s_k, t_k`, the number `ln ρ(A_0 ⋯ A_{n-1})` is the maximum over cyclic sequences `p` in `(0, 1)` of
  `∑_k (pot M p_k p_{k+1} - η(p_k) + (1 - p_k) ln s_k + p_k ln t_k)`, where `η` is the binary entropy.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

/-- `ln (α + β e^y + γ e^x + δ e^{x+y}) - p x - q y`. -/
noncomputable def pot0 (M : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.log (M 0 0 + M 0 1 * Real.exp z.2 + M 1 0 * Real.exp z.1 +
    M 1 1 * (Real.exp z.1 * Real.exp z.2)) - p * z.1 - q * z.2

/-- The infimum of `pot0 M p q`. -/
noncomputable def pot (M : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ) : ℝ :=
  ⨅ z : ℝ × ℝ, pot0 M p q z

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

/-- Concavity of the logarithm for four weights, which takes the place of Fact 0.5. -/
theorem log_four (w x : Fin 2 → Fin 2 → ℝ) (hw : ∀ a b, 0 ≤ w a b) (hx : ∀ a b, 0 < x a b)
    (hsum : w 0 0 + w 0 1 + w 1 0 + w 1 1 = 1) :
    w 0 0 * Real.log (x 0 0) + w 0 1 * Real.log (x 0 1) + w 1 0 * Real.log (x 1 0) +
        w 1 1 * Real.log (x 1 1) ≤
      Real.log (w 0 0 * x 0 0 + w 0 1 * x 0 1 + w 1 0 * x 1 0 + w 1 1 * x 1 1) := by
  set S := w 0 0 * x 0 0 + w 0 1 * x 0 1 + w 1 0 * x 1 0 + w 1 1 * x 1 1 with hS
  have n := fun a b => mul_nonneg (hw a b) (hx a b).le
  have hSpos : 0 < S := by
    by_contra hc
    have z : ∀ a b, w a b = 0 := by
      intro a b
      have : w a b * x a b = 0 := by
        have := n 0 0
        have := n 0 1
        have := n 1 0
        have := n 1 1
        fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
      exact (mul_eq_zero.1 this).resolve_right (hx a b).ne'
    rw [z, z, z, z] at hsum
    norm_num at hsum
  have key : ∀ a b, w a b * Real.log (x a b) ≤ w a b * Real.log S + w a b * (x a b / S - 1) := by
    intro a b
    have h := Real.log_le_sub_one_of_pos (div_pos (hx a b) hSpos)
    rw [Real.log_div (hx a b).ne' hSpos.ne'] at h
    nlinarith [mul_le_mul_of_nonneg_left h (hw a b)]
  have hone : w 0 0 * (x 0 0 / S) + w 0 1 * (x 0 1 / S) + w 1 0 * (x 1 0 / S) +
      w 1 1 * (x 1 1 / S) = 1 := by
    rw [show w 0 0 * (x 0 0 / S) + w 0 1 * (x 0 1 / S) + w 1 0 * (x 1 0 / S) +
      w 1 1 * (x 1 1 / S) = S / S by rw [hS]; ring, div_self hSpos.ne']
  have e : (w 0 0 + w 0 1 + w 1 0 + w 1 1) * Real.log S = Real.log S := by rw [hsum, one_mul]
  linarith [key 0 0, key 0 1, key 1 0, key 1 1]

/-- For positive vectors `a, b` the quantity of which `pot` is the infimum, before normalisation. -/
theorem pot0_of_vec (hM : ∀ a b, 0 < M a b) (p q : ℝ) {a b : Fin 2 → ℝ} (ha : ∀ x, 0 < a x)
    (hb : ∀ x, 0 < b x) :
    pot0 M p q (Real.log (a 1) - Real.log (a 0), Real.log (b 1) - Real.log (b 0)) =
      Real.log (bil M a b) - (1 - p) * Real.log (a 0) - p * Real.log (a 1) -
        (1 - q) * Real.log (b 0) - q * Real.log (b 1) := by
  have a0 := ha 0
  have a1 := ha 1
  have b0 := hb 0
  have b1 := hb 1
  have hB : 0 < bil M a b := bil_pos (Ty.of_pos 0 hM) ha hb
  have e : M 0 0 + M 0 1 * Real.exp (Real.log (b 1) - Real.log (b 0)) +
      M 1 0 * Real.exp (Real.log (a 1) - Real.log (a 0)) +
      M 1 1 * (Real.exp (Real.log (a 1) - Real.log (a 0)) *
        Real.exp (Real.log (b 1) - Real.log (b 0))) = bil M a b / (a 0 * b 0) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log a0, Real.exp_log a1, Real.exp_log b0,
      Real.exp_log b1]
    simp only [bil]; field_simp; ring
  simp only [pot0]
  rw [e, Real.log_div hB.ne' (by positivity), Real.log_mul a0.ne' b0.ne']
  ring

theorem pot0_eq_vec (p q : ℝ) (z : ℝ × ℝ) :
    pot0 M p q z = Real.log (bil M ![1, Real.exp z.1] ![1, Real.exp z.2]) - p * z.1 - q * z.2 := by
  simp only [pot0, bil, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 3; ring

theorem pot0_bdd (hM : ∀ a b, 0 < M a b) {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : BddBelow (Set.range (pot0 M p q)) := by
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨q0, q1⟩ := hq
  have p1' : 0 < 1 - p := by linarith
  have q1' : 0 < 1 - q := by linarith
  let w : Fin 2 → Fin 2 → ℝ := ![![(1 - p) * (1 - q), (1 - p) * q], ![p * (1 - q), p * q]]
  have hw : ∀ a b, 0 < w a b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp only [w] <;>
      exact mul_pos (by assumption) (by assumption)
  refine ⟨w 0 0 * Real.log (M 0 0 / w 0 0) + w 0 1 * Real.log (M 0 1 / w 0 1) +
    w 1 0 * Real.log (M 1 0 / w 1 0) + w 1 1 * Real.log (M 1 1 / w 1 1), ?_⟩
  rintro _ ⟨z, rfl⟩
  let y : Fin 2 → Fin 2 → ℝ := ![![1, Real.exp z.2], ![Real.exp z.1, Real.exp z.1 * Real.exp z.2]]
  have hy : ∀ a b, 0 < y a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [y] <;> positivity
  have h := log_four w (fun a b => M a b / w a b * y a b) (fun a b => (hw a b).le)
    (fun a b => mul_pos (div_pos (hM a b) (hw a b)) (hy a b)) (by simp [w]; ring)
  have l : ∀ a b, Real.log (M a b / w a b * y a b) = Real.log (M a b / w a b) + Real.log (y a b) :=
    fun a b => Real.log_mul (div_pos (hM a b) (hw a b)).ne' (hy a b).ne'
  have c : ∀ a b, w a b * (M a b / w a b * y a b) = M a b * y a b := fun a b => by
    have := (hw a b).ne'; field_simp
  simp only [l, c] at h
  have y00 : Real.log (y 0 0) = 0 := by simp [y]
  have y01 : Real.log (y 0 1) = z.2 := by simp [y]
  have y10 : Real.log (y 1 0) = z.1 := by simp [y]
  have y11 : Real.log (y 1 1) = z.1 + z.2 := by
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Real.exp_add, Real.log_exp]
  rw [y00, y01, y10, y11] at h
  have e : pot0 M p q z = Real.log (M 0 0 * y 0 0 + M 0 1 * y 0 1 + M 1 0 * y 1 0 +
      M 1 1 * y 1 1) - p * z.1 - q * z.2 := by simp [pot0, y]
  rw [e]
  have w1 : w 0 1 + w 1 1 = q := by simp [w]; ring
  have w2 : w 1 0 + w 1 1 = p := by simp [w]; ring
  have : w 0 1 * z.2 + w 1 0 * z.1 + w 1 1 * (z.1 + z.2) = p * z.1 + q * z.2 := by
    rw [← w1, ← w2]; ring
  linarith

theorem pot_le (hM : ∀ a b, 0 < M a b) {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ × ℝ) : pot M p q ≤ pot0 M p q z :=
  ciInf_le (pot0_bdd hM hp hq) z

/-- Symmetry of `pot`, which takes the place of the symmetry of the function `E` of Section 2. -/
theorem pot_symm (hsym : M 1 0 = M 0 1) (p q : ℝ) : pot M p q = pot M q p := by
  have h : ∀ z : ℝ × ℝ, pot0 M p q z = pot0 M q p z.swap := fun z => by
    simp only [pot0, hsym, Prod.fst_swap, Prod.snd_swap]
    rw [show M 0 0 + M 0 1 * Real.exp z.2 + M 0 1 * Real.exp z.1 +
      M 1 1 * (Real.exp z.1 * Real.exp z.2) = M 0 0 + M 0 1 * Real.exp z.1 + M 0 1 * Real.exp z.2 +
      M 1 1 * (Real.exp z.2 * Real.exp z.1) by ring]
    ring
  exact (Equiv.prodComm ℝ ℝ).iInf_congr fun z => (h z).symm

/-- The pointwise inequality behind Corollary 3.3. -/
theorem log_mixed (hM : ∀ a b, 0 < M a b) (x x' y y' : ℝ)
    (h : 0 ≤ M.det * ((Real.exp x' - Real.exp x) * (Real.exp y' - Real.exp y))) (p q p' q' : ℝ) :
    pot0 M p q' (x, y') + pot0 M p' q (x', y) ≤ pot0 M p q (x, y) + pot0 M p' q' (x', y') := by
  have pos : ∀ x y : ℝ, 0 < M 0 0 + M 0 1 * Real.exp y + M 1 0 * Real.exp x +
      M 1 1 * (Real.exp x * Real.exp y) := fun x y => by
    have := hM 0 0; have := hM 0 1; have := hM 1 0; have := hM 1 1; positivity
  have key : Real.log (M 0 0 + M 0 1 * Real.exp y' + M 1 0 * Real.exp x +
        M 1 1 * (Real.exp x * Real.exp y')) + Real.log (M 0 0 + M 0 1 * Real.exp y +
        M 1 0 * Real.exp x' + M 1 1 * (Real.exp x' * Real.exp y)) ≤
      Real.log (M 0 0 + M 0 1 * Real.exp y + M 1 0 * Real.exp x +
        M 1 1 * (Real.exp x * Real.exp y)) + Real.log (M 0 0 + M 0 1 * Real.exp y' +
        M 1 0 * Real.exp x' + M 1 1 * (Real.exp x' * Real.exp y')) := by
    rw [← Real.log_mul (pos _ _).ne' (pos _ _).ne', ← Real.log_mul (pos _ _).ne' (pos _ _).ne']
    apply Real.log_le_log (mul_pos (pos _ _) (pos _ _))
    rw [Matrix.det_fin_two] at h
    nlinarith [h]
  simp only [pot0]
  linarith

theorem add_ciInf_le {f g : ℝ × ℝ → ℝ} {c : ℝ} (h : ∀ z z', c ≤ f z + g z') :
    c ≤ (⨅ z, f z) + ⨅ z, g z := by
  have h1 : ∀ z', c - g z' ≤ ⨅ z, f z := fun z' => le_ciInf fun z => by linarith [h z z']
  have h2 : c - (⨅ z, f z) ≤ ⨅ z, g z := le_ciInf fun z' => by linarith [h1 z']
  linarith

/-- Corollary 3.3 for `det M > 0`, the weak inequality. A case distinction replaces the integral of the
mixed derivative. -/
theorem pot_four_point_pos (hM : ∀ a b, 0 < M a b) (hdet : 0 < M.det) {p p' q q' : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hq' : q' ∈ Set.Ioo (0 : ℝ) 1) (hpp : p ≤ p') (hqq : q ≤ q') :
    pot M p q' + pot M p' q ≤ pot M p q + pot M p' q' := by
  apply add_ciInf_le
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rcases le_total x x' with hx | hx
  · rcases le_total y y' with hy | hy
    · refine le_trans (add_le_add (pot_le hM hp hq' (x, y')) (pot_le hM hp' hq (x', y))) ?_
      apply log_mixed hM
      exact mul_nonneg hdet.le (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hx))
        (sub_nonneg.2 (Real.exp_le_exp.2 hy)))
    · refine le_trans (add_le_add (pot_le hM hp hq' (x, y)) (pot_le hM hp' hq (x', y'))) ?_
      simp only [pot0]
      nlinarith [mul_nonneg (sub_nonneg.2 hqq) (sub_nonneg.2 hy)]
  · refine le_trans (add_le_add (pot_le hM hp hq' (x', y')) (pot_le hM hp' hq (x, y))) ?_
    simp only [pot0]
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hx)]

/-- Corollary 3.3 for `det M < 0`, the weak inequality. -/
theorem pot_four_point_neg (hM : ∀ a b, 0 < M a b) (hdet : M.det < 0) {p p' q q' : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hq' : q' ∈ Set.Ioo (0 : ℝ) 1) (hpp : p ≤ p') (hqq : q ≤ q') :
    pot M p q + pot M p' q' ≤ pot M p q' + pot M p' q := by
  apply add_ciInf_le
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rcases le_total x x' with hx | hx
  · rcases le_total y' y with hy | hy
    · refine le_trans (add_le_add (pot_le hM hp hq (x, y')) (pot_le hM hp' hq' (x', y))) ?_
      apply log_mixed hM
      exact mul_nonneg_of_nonpos_of_nonpos hdet.le (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 (Real.exp_le_exp.2 hx)) (sub_nonpos.2 (Real.exp_le_exp.2 hy)))
    · refine le_trans (add_le_add (pot_le hM hp hq (x, y)) (pot_le hM hp' hq' (x', y'))) ?_
      simp only [pot0]
      nlinarith [mul_nonneg (sub_nonneg.2 hqq) (sub_nonneg.2 hy)]
  · refine le_trans (add_le_add (pot_le hM hp hq (x', y')) (pot_le hM hp' hq' (x, y))) ?_
    simp only [pot0]
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hx)]

/-- The terms of the variational formula that belong to one factor: `U_D(p) - η(p)`. -/
noncomputable def site (s t p : ℝ) : ℝ :=
  (1 - p) * Real.log s + p * Real.log t - Real.binEntropy p

theorem binEntropy_eq (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

/-- `<b(p), ln u>` for the law `b(p) = (1 - p, p)`. -/
noncomputable def avg (p : ℝ) (u : Fin 2 → ℝ) : ℝ := (1 - p) * Real.log (u 0) + p * Real.log (u 1)

/-- Inequality (2.1), for the normalisation `λ_k = 1`. -/
theorem pot_step_le (hM : ∀ a b, 0 < M a b) {s t p q : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {u u' : Fin 2 → ℝ}
    (hu : ∀ x, 0 < u x) (hu' : ∀ x, 0 < u' x) (hchain : u = (diagMat s t * M) *ᵥ u') :
    pot M p q + site s t p ≤ avg p u - avg q u' := by
  have p1 : 0 < 1 - p := by linarith [hp.2]
  have p0 := hp.1
  have u0 := hu 0
  have u1 := hu 1
  have c0 := (diag_mulVec M s t u').1
  have c1 := (diag_mulVec M s t u').2
  rw [← hchain] at c0 c1
  let a : Fin 2 → ℝ := ![(1 - p) * s / u 0, p * t / u 1]
  have ha : ∀ x, 0 < a x := by intro x; fin_cases x <;> simp [a] <;> positivity
  have hab : bil M a u' = 1 := by
    have e0 : M 0 0 * u' 0 + M 0 1 * u' 1 = u 0 / s := by rw [c0]; field_simp
    have e1 : M 1 0 * u' 0 + M 1 1 * u' 1 = u 1 / t := by rw [c1]; field_simp
    simp only [bil, e0, e1, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  have h := pot_le hM hp hq (Real.log (a 1) - Real.log (a 0), Real.log (u' 1) - Real.log (u' 0))
  rw [pot0_of_vec hM p q ha hu', hab, Real.log_one] at h
  have l0 : Real.log (a 0) = Real.log (1 - p) + Real.log s - Real.log (u 0) := by
    simp only [a, Matrix.cons_val_zero]
    rw [Real.log_div (by positivity) u0.ne', Real.log_mul p1.ne' hs.ne']
  have l1 : Real.log (a 1) = Real.log p + Real.log t - Real.log (u 1) := by
    simp only [a, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.log_div (by positivity) u1.ne', Real.log_mul p0.ne' ht.ne']
  rw [l0, l1] at h
  rw [site, avg, avg, binEntropy_eq]
  linarith

/-- The equality case of (2.1): the marginals come from the left and right vectors `l` and `u`. -/
theorem le_pot_step (hM : ∀ a b, 0 < M a b) {s t c : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    {u u' l l' : Fin 2 → ℝ} (hu : ∀ x, 0 < u x) (hu' : ∀ x, 0 < u' x) (hl : ∀ x, 0 < l x)
    (hchain : u = (diagMat s t * M) *ᵥ u') (hchain' : l' = l ᵥ* (diagMat s t * M))
    (hsum : l 0 * u 0 + l 1 * u 1 = c) :
    avg (l 1 * u 1 / c) u - avg (l' 1 * u' 1 / c) u' ≤
      pot M (l 1 * u 1 / c) (l' 1 * u' 1 / c) + site s t (l 1 * u 1 / c) := by
  have u0 := hu 0
  have u1 := hu 1
  have w0 := hu' 0
  have w1 := hu' 1
  have l0 := hl 0
  have l1 := hl 1
  have c0 := (diag_mulVec M s t u').1
  have c1 := (diag_mulVec M s t u').2
  rw [← hchain] at c0 c1
  have d1 : l' 1 = l 0 * s * M 0 1 + l 1 * t * M 1 1 := by
    rw [hchain']
    simp [diagMat, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]; ring
  set p := l 1 * u 1 / c with hp
  set q := l' 1 * u' 1 / c with hq
  have p0 : 0 < p := by positivity
  have hp1 : 1 - p = l 0 * u 0 / c := by rw [hp, ← hsum]; field_simp; ring
  have p1 : 0 < 1 - p := by rw [hp1]; positivity
  let D : Fin 2 → ℝ := ![s, t]
  have hD : ∀ x, 0 < D x := by intro x; fin_cases x <;> simp [D, hs, ht]
  let w : Fin 2 → Fin 2 → ℝ := fun a b => l a * D a * M a b * u' b / c
  have hw : ∀ a b, 0 < w a b := fun a b => by
    have := hl a; have := hD a; have := hM a b; have := hu' b; positivity
  have r0 : w 0 0 + w 0 1 = 1 - p := by rw [hp1, c0]; simp [w, D]; field_simp
  have r1 : w 1 0 + w 1 1 = p := by rw [hp, c1]; simp [w, D]; field_simp
  have r2 : w 0 1 + w 1 1 = q := by rw [hq, d1]; simp [w, D]; field_simp
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro z
  rw [pot0_eq_vec]
  set a : Fin 2 → ℝ := ![1, Real.exp z.1]
  set b : Fin 2 → ℝ := ![1, Real.exp z.2]
  have ha : ∀ x, 0 < a x := by intro x; fin_cases x <;> simp [a]; positivity
  have hb : ∀ x, 0 < b x := by intro x; fin_cases x <;> simp [b]; positivity
  have h := log_four w (fun x y => a x * b y * c / (l x * D x * u' y)) (fun x y => (hw x y).le)
    (fun x y => by
      have := ha x; have := hb y; have := hl x; have := hD x; have := hu' y; positivity)
    (by linarith)
  have hval : ∀ x y, w x y * (a x * b y * c / (l x * D x * u' y)) = a x * M x y * b y := by
    intro x y
    have := (hl x).ne'; have := (hD x).ne'; have := (hu' y).ne'
    simp only [w]; field_simp
  have hlog : ∀ x y, Real.log (a x * b y * c / (l x * D x * u' y)) =
      Real.log (a x) + Real.log (b y) + Real.log c - Real.log (l x) - Real.log (D x) -
        Real.log (u' y) := by
    intro x y
    have e1 := (ha x).ne'; have e2 := (hb y).ne'; have e3 := (hl x).ne'
    have e4 := (hD x).ne'; have e5 := (hu' y).ne'
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hc.ne',
      Real.log_mul e1 e2, Real.log_mul (by positivity) e5, Real.log_mul e3 e4]
    ring
  simp only [hval, hlog] at h
  rw [show a 0 * M 0 0 * b 0 + a 0 * M 0 1 * b 1 + a 1 * M 1 0 * b 0 + a 1 * M 1 1 * b 1 =
    bil M a b by simp only [bil]; ring] at h
  have a0 : Real.log (a 0) = 0 := by simp [a]
  have a1 : Real.log (a 1) = z.1 := by simp [a]
  have b0 : Real.log (b 0) = 0 := by simp [b]
  have b1 : Real.log (b 1) = z.2 := by simp [b]
  have D0 : D 0 = s := rfl
  have D1 : D 1 = t := rfl
  rw [a0, a1, b0, b1, D0, D1] at h
  have lp : Real.log p = Real.log (l 1) + Real.log (u 1) - Real.log c := by
    rw [hp, Real.log_div (by positivity) hc.ne', Real.log_mul l1.ne' u1.ne']
  have lp1 : Real.log (1 - p) = Real.log (l 0) + Real.log (u 0) - Real.log c := by
    rw [hp1, Real.log_div (by positivity) hc.ne', Real.log_mul l0.ne' u0.ne']
  rw [site, avg, avg, binEntropy_eq, lp, lp1]
  have r3 : w 0 0 = 1 - p - w 0 1 := by linarith
  have r4 : w 1 0 = p - w 1 1 := by linarith
  have r5 : w 0 1 = q - w 1 1 := by linarith
  rw [r3, r4, r5] at h
  linarith

section Variational

variable (hM : ∀ a b, 0 < M a b) (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
  (n : ℕ) (hn : 0 < n)

include hM hs ht hn

/-- Proposition 2.1 (a), for `p` in the open interval. -/
theorem value_le_log (p : ℕ → ℝ) (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1) (hpn : p n = p 0) :
    ∑ k ∈ Finset.range n, (pot M (p k) (p (k + 1)) + site (s k) (t k) (p k)) ≤
      Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)) := by
  have hA : ∀ k, Ty 0 (diagMat (s k) (t k) * M) := fun k =>
    (Ty.of_pos 0 hM).diagMat_mul (hs k) (ht k)
  obtain ⟨u, -, hu, -, hchain, -, hu0, -⟩ := exists_chain _ n hn fun k _ => hA k
  set R := specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)
  have hun := hu n le_rfl
  have hR : 0 < R := by
    have h := hu 0 (Nat.zero_le _) 0
    rw [hu0] at h
    exact pos_of_mul_pos_left h (hun 0).le
  have hstep : ∀ k ∈ Finset.range n, pot M (p k) (p (k + 1)) + site (s k) (t k) (p k) ≤
      avg (p k) (u k) - avg (p (k + 1)) (u (k + 1)) := fun k hk => by
    have hk := Finset.mem_range.1 hk
    exact pot_step_le hM (hs k) (ht k) (hp k) (hp (k + 1)) (hu k hk.le) (hu (k + 1) hk)
      (hchain k hk)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_range_sub' (fun k => avg (p k) (u k)) n, hpn, avg, avg, hu0]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Real.log_mul hR.ne' (hun 0).ne', Real.log_mul hR.ne' (hun 1).ne']
  linarith

/-- Proposition 2.1 (b). With `value_le_log` the inequality is an equality. -/
theorem exists_value_eq_log : ∃ p : ℕ → ℝ, (∀ k ≤ n, p k ∈ Set.Ioo (0 : ℝ) 1) ∧ p n = p 0 ∧
    Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)) ≤
      ∑ k ∈ Finset.range n, (pot M (p k) (p (k + 1)) + site (s k) (t k) (p k)) := by
  have hA : ∀ k, Ty 0 (diagMat (s k) (t k) * M) := fun k =>
    (Ty.of_pos 0 hM).diagMat_mul (hs k) (ht k)
  obtain ⟨u, l, hu, hl, hchain, hchain', hu0, hln⟩ := exists_chain _ n hn fun k _ => hA k
  set R := specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)
  have hun := hu n le_rfl
  have hR : 0 < R := by
    have h := hu 0 (Nat.zero_le _) 0
    rw [hu0] at h
    exact pos_of_mul_pos_left h (hun 0).le
  set c := l 0 0 * u 0 0 + l 0 1 * u 0 1 with hcdef
  have hc : 0 < c := add_pos (mul_pos (hl 0 (Nat.zero_le _) 0) (hu 0 (Nat.zero_le _) 0))
    (mul_pos (hl 0 (Nat.zero_le _) 1) (hu 0 (Nat.zero_le _) 1))
  have hconst : ∀ k ≤ n, l k 0 * u k 0 + l k 1 * u k 1 = c := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega), hchain k (by omega), hchain' k (by omega)]
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hpn : l n 1 * u n 1 / c = l 0 1 * u 0 1 / c := by
    rw [hln, hu0]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨fun k => l k 1 * u k 1 / c, ?_, hpn, ?_⟩
  · intro k hk
    have h := hconst k hk
    have := mul_pos (hl k hk 0) (hu k hk 0)
    have h1 := mul_pos (hl k hk 1) (hu k hk 1)
    exact ⟨div_pos h1 hc, (div_lt_one hc).2 (by linarith)⟩
  · have hstep : ∀ k ∈ Finset.range n, avg (l k 1 * u k 1 / c) (u k) -
        avg (l (k + 1) 1 * u (k + 1) 1 / c) (u (k + 1)) ≤
        pot M (l k 1 * u k 1 / c) (l (k + 1) 1 * u (k + 1) 1 / c) +
          site (s k) (t k) (l k 1 * u k 1 / c) := fun k hk => by
      have hk := Finset.mem_range.1 hk
      exact le_pot_step hM (hs k) (ht k) hc (hu k hk.le) (hu (k + 1) hk) (hl k hk.le)
        (hchain k hk) (hchain' k hk) (hconst k hk.le)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hstep)
    rw [Finset.sum_range_sub' (fun k => avg (l k 1 * u k 1 / c) (u k)) n, hpn, avg, avg, hu0]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.log_mul hR.ne' (hun 0).ne', Real.log_mul hR.ne' (hun 1).ne']
    ring

end Variational

end SignDetDecidesCyclicOrderMaximizesSpectral
