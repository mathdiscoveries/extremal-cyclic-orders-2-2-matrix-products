/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SignDetDecidesCyclicOrderMaximizesSpectral.Defs

/-!
# The spectral radius of a nonnegative 2 by 2 matrix

For a real 2 by 2 matrix `X` with nonnegative entries, trace `T` and determinant `Δ`, the spectral
radius is `(T + √(T² - 4Δ)) / 2`, and `T² - 4Δ ≥ 0`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

/-- Fact 0.1, the sign of the discriminant. -/
theorem disc_nonneg (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) :
    0 ≤ X.trace ^ 2 - 4 * X.det := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  nlinarith [sq_nonneg (X 0 0 - X 1 1), mul_nonneg (h 0 1) (h 1 0)]

/-- The complex eigenvalues are the roots of the characteristic polynomial. -/
theorem mem_spectrum_map_iff (X : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (X.map (algebraMap ℝ ℂ)) ↔ z ^ 2 - X.trace * z + X.det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Complex.coe_algebraMap]
  push_cast
  constructor <;> intro h <;> simp at h ⊢ <;> linear_combination h

/-- Fact 0.1, the formula for the spectral radius. -/
theorem specRadius_eq (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) :
    specRadius X = (X.trace + √(X.trace ^ 2 - 4 * X.det)) / 2 := by
  have hd := disc_nonneg X h
  have hT : 0 ≤ X.trace := by
    rw [Matrix.trace_fin_two]; exact add_nonneg (h 0 0) (h 1 1)
  have hs := Real.sqrt_nonneg (X.trace ^ 2 - 4 * X.det)
  have hsq := Real.sq_sqrt hd
  set q := √(X.trace ^ 2 - 4 * X.det) with hq
  have hr : 0 ≤ (X.trace + q) / 2 := by positivity
  have hfac : ∀ z : ℂ, z ∈ spectrum ℂ (X.map (algebraMap ℝ ℂ)) ↔
      (z = (((X.trace + q) / 2 : ℝ) : ℂ) ∨ z = (((X.trace - q) / 2 : ℝ) : ℂ)) := by
    intro z
    have hc : ((q : ℂ)) ^ 2 = (X.trace : ℂ) ^ 2 - 4 * (X.det : ℂ) := by exact_mod_cast hsq
    rw [mem_spectrum_map_iff, ← sub_eq_zero (b := (((X.trace + q) / 2 : ℝ) : ℂ)),
      ← sub_eq_zero (b := (((X.trace - q) / 2 : ℝ) : ℂ)), ← mul_eq_zero]
    push_cast
    constructor <;> intro h'
    · linear_combination h' - (1 / 4) * hc
    · linear_combination h' + (1 / 4) * hc
  have key : spectralRadius ℂ (X.map (algebraMap ℝ ℂ)) = ENNReal.ofReal ((X.trace + q) / 2) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      rw [← enorm_eq_nnnorm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rcases (hfac z).1 hz with rfl | rfl
      · rw [Complex.norm_real, Real.norm_of_nonneg hr]
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    · have hmem := (hfac _).2 (Or.inl rfl)
      have := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (X.map (algebraMap ℝ ℂ))) =>
        (‖z‖₊ : ENNReal)) _ hmem
      rw [← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hr] at this
      exact this
  rw [specRadius, key, ENNReal.toReal_ofReal hr]

/-- The spectral radius of a nonnegative diagonal matrix, used in the tests of the definitions. -/
theorem specRadius_diagMat (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    specRadius (diagMat s t) = max s t := by
  rw [specRadius_eq _ (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [diagMat, hs, ht])]
  have h1 : (diagMat s t).trace = s + t := by simp [diagMat, Matrix.trace_fin_two]
  have h2 : (diagMat s t).det = s * t := by simp [diagMat, Matrix.det_fin_two]
  rw [h1, h2, show (s + t) ^ 2 - 4 * (s * t) = (s - t) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total s t with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

end SignDetDecidesCyclicOrderMaximizesSpectral
