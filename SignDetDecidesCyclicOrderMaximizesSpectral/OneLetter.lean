/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.Perron

/-!
# Comparison with the one-letter spectral radii

Let `M` be a symmetric nonnegative 2 by 2 matrix with positive off-diagonal entry and a positive
diagonal entry, and `A_k = diag(s_k, t_k) M` with all `s_k, t_k > 0`. For `n ≥ 1` factors, read
cyclically, this file compares `ln ρ(A_0 ⋯ A_{n-1})` with the sum of the numbers `ln ρ(A_k)`:

* `sum_log_le_of_det_neg`: if `det M < 0`, the sum is at most `ln ρ(A_0 ⋯ A_{n-1})`, and it is smaller
  if two of the ratios `t_k / s_k` differ;
* `log_le_sum_of_det_pos`: if `det M > 0`, the sum is at least `ln ρ(A_0 ⋯ A_{n-1})`, and it is larger
  if two of the ratios differ;
* `log_eq_sum_of_ratio_eq`: if all ratios are equal, the two numbers are equal (either sign of `det M`).

The first two rest on the identity `(aᵀMb)² - (aᵀMa)(bᵀMb) = -det(M) (a_0 b_1 - a_1 b_0)²`, or on its
analogue for `M D M`, applied along the vectors of `exists_chain`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

/-- The bilinear form `aᵀ M b`. -/
def bil (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) : ℝ :=
  a 0 * (M 0 0 * b 0 + M 0 1 * b 1) + a 1 * (M 1 0 * b 0 + M 1 1 * b 1)

theorem bil_pos {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) {a b : Fin 2 → ℝ}
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) : 0 < bil M a b := by
  have h0 := hM.mulVec_pos hb 0
  have h1 := hM.mulVec_pos hb 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  exact add_pos (mul_pos (ha 0) h0) (mul_pos (ha 1) h1)

theorem diagMat_mul_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) (b : Fin 2) :
    (diagMat s t * M) 0 b = s * M 0 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [diagMat]

theorem diagMat_mul_one (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) (b : Fin 2) :
    (diagMat s t * M) 1 b = t * M 1 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [diagMat]

/-- The components of `x = diag(s,t) M y`. -/
theorem diag_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) (y : Fin 2 → ℝ) :
    ((diagMat s t * M) *ᵥ y) 0 = s * (M 0 0 * y 0 + M 0 1 * y 1) ∧
      ((diagMat s t * M) *ᵥ y) 1 = t * (M 1 0 * y 0 + M 1 1 * y 1) := by
  constructor <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagMat_mul_zero, diagMat_mul_one] <;>
    ring

/-- Concavity of the logarithm, which takes the place of Fact 0.5 in this file. -/
theorem log_quad (w0 m w1 y0 y1 : ℝ) (h0 : 0 ≤ w0) (hm : 0 < m) (h1 : 0 ≤ w1)
    (hsum : w0 + 2 * m + w1 = 1) (hy0 : 0 < y0) (hy1 : 0 < y1) :
    2 * (w0 + m) * Real.log y0 + 2 * (w1 + m) * Real.log y1 ≤
        Real.log (w0 * y0 ^ 2 + 2 * m * (y0 * y1) + w1 * y1 ^ 2) ∧
      (0 < w0 + w1 → y0 ≠ y1 →
        2 * (w0 + m) * Real.log y0 + 2 * (w1 + m) * Real.log y1 <
          Real.log (w0 * y0 ^ 2 + 2 * m * (y0 * y1) + w1 * y1 ^ 2)) := by
  set S := w0 * y0 ^ 2 + 2 * m * (y0 * y1) + w1 * y1 ^ 2 with hS
  have hSpos : 0 < S := by positivity
  have e0 : Real.log (y0 ^ 2 / S) = 2 * Real.log y0 - Real.log S := by
    rw [Real.log_div (by positivity) hSpos.ne', Real.log_pow]; norm_num
  have e1 : Real.log (y1 ^ 2 / S) = 2 * Real.log y1 - Real.log S := by
    rw [Real.log_div (by positivity) hSpos.ne', Real.log_pow]; norm_num
  have em : Real.log (y0 * y1 / S) = Real.log y0 + Real.log y1 - Real.log S := by
    rw [Real.log_div (by positivity) hSpos.ne', Real.log_mul hy0.ne' hy1.ne']
  have l0 := Real.log_le_sub_one_of_pos (show 0 < y0 ^ 2 / S by positivity)
  have l1 := Real.log_le_sub_one_of_pos (show 0 < y1 ^ 2 / S by positivity)
  have lm := Real.log_le_sub_one_of_pos (show 0 < y0 * y1 / S by positivity)
  have hone : w0 * (y0 ^ 2 / S - 1) + 2 * m * (y0 * y1 / S - 1) + w1 * (y1 ^ 2 / S - 1) = 0 := by
    have : w0 * (y0 ^ 2 / S) + 2 * m * (y0 * y1 / S) + w1 * (y1 ^ 2 / S) = 1 := by
      rw [show w0 * (y0 ^ 2 / S) + 2 * m * (y0 * y1 / S) + w1 * (y1 ^ 2 / S) = S / S by
        rw [hS]; ring, div_self hSpos.ne']
    linarith
  have key : w0 * Real.log (y0 ^ 2 / S) + 2 * m * Real.log (y0 * y1 / S) +
      w1 * Real.log (y1 ^ 2 / S) =
      2 * (w0 + m) * Real.log y0 + 2 * (w1 + m) * Real.log y1 - Real.log S := by
    rw [e0, e1, em]; linear_combination (-Real.log S) * hsum
  have m0 := mul_le_mul_of_nonneg_left l0 h0
  have m1 := mul_le_mul_of_nonneg_left l1 h1
  have mm := mul_le_mul_of_nonneg_left lm (show 0 ≤ 2 * m by positivity)
  refine ⟨by linarith, fun hw hne => ?_⟩
  by_cases hmS : y0 * y1 = S
  · have n0 : y0 ^ 2 / S ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hSpos.ne', ← hmS]
      intro h
      exact hne (mul_left_cancel₀ hy0.ne' (by linarith))
    have n1 : y1 ^ 2 / S ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hSpos.ne', ← hmS]
      intro h
      exact hne (mul_right_cancel₀ hy1.ne' (by linarith))
    have s0 := Real.log_lt_sub_one_of_pos (show 0 < y0 ^ 2 / S by positivity) n0
    have s1 := Real.log_lt_sub_one_of_pos (show 0 < y1 ^ 2 / S by positivity) n1
    rcases h0.lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left s0 h
      linarith
    · have := mul_lt_mul_of_pos_left s1 (show 0 < w1 by linarith)
      linarith
  · have nm : y0 * y1 / S ≠ 1 := by rwa [Ne, div_eq_one_iff_eq hSpos.ne']
    have sm := Real.log_lt_sub_one_of_pos (show 0 < y0 * y1 / S by positivity) nm
    have := mul_lt_mul_of_pos_left sm (show 0 < 2 * m by positivity)
    linarith

/-- The logarithm of `vᵀMv ∏_x (u_x / v_x)^{2 μ_x}` with the weights `μ_x = v_x (Mv)_x / vᵀMv`. It
takes the place of the value of the one-letter maximum (7.2) at the point belonging to `v`. -/
noncomputable def psi (M : Matrix (Fin 2) (Fin 2) ℝ) (v u : Fin 2 → ℝ) : ℝ :=
  Real.log (bil M v v) +
    2 * (v 0 * (M 0 0 * v 0 + M 0 1 * v 1) / bil M v v * (Real.log (u 0) - Real.log (v 0)) +
      v 1 * (M 1 0 * v 0 + M 1 1 * v 1) / bil M v v * (Real.log (u 1) - Real.log (v 1)))

theorem psi_le {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) (hsym : M 1 0 = M 0 1)
    {v u : Fin 2 → ℝ} (hv : ∀ x, 0 < v x) (hu : ∀ x, 0 < u x) :
    psi M v u ≤ Real.log (bil M u u) ∧
      (u 0 * v 1 ≠ u 1 * v 0 → psi M v u < Real.log (bil M u u)) := by
  have hN := bil_pos hM hv hv
  have hU := bil_pos hM hu hu
  have v0 := hv 0
  have v1 := hv 1
  have u0 := hu 0
  have u1 := hu 1
  have hw := log_quad (v 0 * M 0 0 * v 0 / bil M v v) (v 0 * M 0 1 * v 1 / bil M v v)
    (v 1 * M 1 1 * v 1 / bil M v v) (u 0 / v 0) (u 1 / v 1)
    (div_nonneg (mul_nonneg (mul_nonneg v0.le (hM.nonneg 0 0)) v0.le) hN.le)
    (div_pos (mul_pos (mul_pos v0 hM.off01) v1) hN)
    (div_nonneg (mul_nonneg (mul_nonneg v1.le (hM.nonneg 1 1)) v1.le) hN.le)
    (by
      rw [show v 0 * M 0 0 * v 0 / bil M v v + 2 * (v 0 * M 0 1 * v 1 / bil M v v) +
        v 1 * M 1 1 * v 1 / bil M v v = bil M v v / bil M v v by
          simp only [bil, hsym]; ring, div_self hN.ne'])
    (div_pos u0 v0) (div_pos u1 v1)
  have hval : v 0 * M 0 0 * v 0 / bil M v v * (u 0 / v 0) ^ 2 +
      2 * (v 0 * M 0 1 * v 1 / bil M v v) * (u 0 / v 0 * (u 1 / v 1)) +
      v 1 * M 1 1 * v 1 / bil M v v * (u 1 / v 1) ^ 2 = bil M u u / bil M v v := by
    rw [show bil M u u = u 0 * M 0 0 * u 0 + 2 * (u 0 * M 0 1 * u 1) + u 1 * M 1 1 * u 1 by
      simp only [bil, hsym]; ring]
    field_simp
  have hpsi : psi M v u = Real.log (bil M v v) +
      (2 * (v 0 * M 0 0 * v 0 / bil M v v + v 0 * M 0 1 * v 1 / bil M v v) *
          Real.log (u 0 / v 0) +
        2 * (v 1 * M 1 1 * v 1 / bil M v v + v 0 * M 0 1 * v 1 / bil M v v) *
          Real.log (u 1 / v 1)) := by
    rw [Real.log_div u0.ne' v0.ne', Real.log_div u1.ne' v1.ne', psi, hsym]
    ring
  rw [hval, Real.log_div hU.ne' hN.ne'] at hw
  rw [hpsi]
  refine ⟨by linarith [hw.1], fun hne => ?_⟩
  have := hw.2 ?_ ?_
  · linarith
  · rw [← add_div]
    apply div_pos _ hN
    have hd := hM.diag
    have a0 := hM.nonneg 0 0
    have a1 := hM.nonneg 1 1
    fin_cases i
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos v0 hd) v0) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos v1 hd) v1)
  · rw [Ne, div_eq_div_iff v0.ne' v1.ne']
    exact hne

/-- One step of the lower bound of Section 7.2 for `det M < 0`. -/
theorem step_neg {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) (hsym : M 1 0 = M 0 1)
    (hdet : M.det < 0) {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) {v v' u u' : Fin 2 → ℝ}
    (hv : ∀ x, 0 < v x) (hv' : ∀ x, 0 < v' x) (hu : ∀ x, 0 < u x) (hu' : ∀ x, 0 < u' x)
    (hev : (diagMat s t * M) *ᵥ v = r • v) (hchain : u = (diagMat s t * M) *ᵥ u') :
    2 * Real.log r + psi M v' u' ≤ psi M v u ∧
      (v 0 * v' 1 ≠ v 1 * v' 0 → 2 * Real.log r + psi M v' u' < psi M v u) := by
  have hN := bil_pos hM hv hv
  have v0 := hv 0
  have v1 := hv 1
  have u0 := hu 0
  have u1 := hu 1
  let a : Fin 2 → ℝ := fun x => v x ^ 2 / u x
  have ha : ∀ x, 0 < a x := fun x => by have := hv x; have := hu x; positivity
  have c0 := (diag_mulVec M s t u').1
  have c1 := (diag_mulVec M s t u').2
  rw [← hchain] at c0 c1
  have d0 := (diag_mulVec M s t v).1
  have d1 := (diag_mulVec M s t v).2
  rw [hev] at d0 d1
  simp only [Pi.smul_apply, smul_eq_mul] at d0 d1
  have hab : bil M a u' = bil M v v / r := by
    have e0 : M 0 0 * u' 0 + M 0 1 * u' 1 = u 0 / s := by rw [c0]; field_simp
    have e1 : M 1 0 * u' 0 + M 1 1 * u' 1 = u 1 / t := by rw [c1]; field_simp
    have f0 : M 0 0 * v 0 + M 0 1 * v 1 = r * v 0 / s := by rw [d0]; field_simp
    have f1 : M 1 0 * v 0 + M 1 1 * v 1 = r * v 1 / t := by rw [d1]; field_simp
    simp only [bil, a, e0, e1, f0, f1]
    field_simp
  have hid : bil M a u' ^ 2 = bil M a a * bil M u' u' - M.det * (a 0 * u' 1 - a 1 * u' 0) ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [bil, hsym]; ring
  have hA := bil_pos hM ha ha
  have hU := bil_pos hM hu' hu'
  have hsq := sq_nonneg (a 0 * u' 1 - a 1 * u' 0)
  have hle : bil M a a * bil M u' u' ≤ (bil M v v / r) ^ 2 := by
    rw [← hab, hid]; nlinarith
  have hlog : Real.log ((bil M v v / r) ^ 2) = 2 * Real.log (bil M v v) - 2 * Real.log r := by
    rw [Real.log_pow, Real.log_div hN.ne' hr.ne']; push_cast; ring
  have h1 := Real.log_le_log (mul_pos hA hU) hle
  rw [Real.log_mul hA.ne' hU.ne', hlog] at h1
  have hsum : v 0 * (M 0 0 * v 0 + M 0 1 * v 1) / bil M v v +
      v 1 * (M 1 0 * v 0 + M 1 1 * v 1) / bil M v v = 1 := by
    rw [← add_div]; exact div_self hN.ne'
  have hpa : psi M v a = 2 * Real.log (bil M v v) - psi M v u := by
    have la : ∀ x, Real.log (a x) = 2 * Real.log (v x) - Real.log (u x) := fun x => by
      have := hv x
      have := hu x
      simp only [a]
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; norm_num
    simp only [psi, la]; ring
  have p1 := psi_le hM hsym hv ha
  have p2 := psi_le hM hsym hv' hu'
  refine ⟨by linarith [p1.1, p2.1], fun hne => ?_⟩
  by_cases q1 : a 0 * v 1 = a 1 * v 0
  · by_cases q2 : u' 0 * v' 1 = u' 1 * v' 0
    · have q3 : a 0 * u' 1 - a 1 * u' 0 ≠ 0 := by
        intro h
        apply hne
        have a0 := ha 0
        have a1 := ha 1
        have w0 := hu' 0
        have w1 := hu' 1
        have : (v 0 * v' 1 - v 1 * v' 0) * (a 0 * u' 0) = 0 := by
          linear_combination (v 0 * a 0) * q2 - (u' 0 * v' 0) * q1 + (v 0 * v' 0) * h
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h (by positivity)
      have hlt : bil M a a * bil M u' u' < (bil M v v / r) ^ 2 := by
        rw [← hab, hid]; nlinarith [mul_pos (neg_pos.2 hdet) (sq_pos_of_ne_zero q3)]
      have h2 := Real.log_lt_log (mul_pos hA hU) hlt
      rw [Real.log_mul hA.ne' hU.ne', hlog] at h2
      linarith [p1.1, p2.1]
    · linarith [p1.1, p2.2 q2]
  · linarith [p1.2 q1, p2.1]

/-- The case `det M > 0` of Section 7.2: `(Mx)ᵀ D (Mx) ≤ ρ xᵀMx`, with equality only for the multiples
of the eigenvector `v` of `D M`. -/
theorem rayleigh_pos {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M)
    (hsym : M 1 0 = M 0 1) (hdet : 0 < M.det) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {v : Fin 2 → ℝ}
    (hv : ∀ x, 0 < v x)
    (hev : (diagMat s t * M) *ᵥ v = specRadius (diagMat s t * M) • v) (x : Fin 2 → ℝ) :
    s * (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + t * (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 ≤
        specRadius (diagMat s t * M) * bil M x x ∧
      (x 0 * v 1 ≠ x 1 * v 0 →
        s * (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + t * (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 <
          specRadius (diagMat s t * M) * bil M x x) := by
  have hA := hM.diagMat_mul hs ht
  have hr := hA.specRadius_pos
  have hroot := specRadius_root _ hA.nonneg
  have htr : (diagMat s t * M).trace = s * M 0 0 + t * M 1 1 := by
    rw [Matrix.trace_fin_two, diagMat_mul_zero, diagMat_mul_one]
  have hde : (diagMat s t * M).det = s * t * M.det := by
    rw [Matrix.det_mul]; simp [diagMat, Matrix.det_fin_two]
  have d0 := (diag_mulVec M s t v).1
  have d1 := (diag_mulVec M s t v).2
  rw [hev] at d0 d1
  simp only [Pi.smul_apply, smul_eq_mul] at d0 d1
  rw [htr, hde] at hroot
  set r := specRadius (diagMat s t * M)
  have hlt : 0 < s * M 0 0 + t * M 1 1 - r := by
    have : 0 < r * (s * M 0 0 + t * M 1 1 - r) := by
      have : 0 < s * t * M.det := by positivity
      linarith
    exact pos_of_mul_pos_right this hr.le
  have v0 := hv 0
  have v1 := hv 1
  have hb := hM.off01
  have hid : v 0 * v 1 * (r * bil M x x -
      (s * (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + t * (M 1 0 * x 0 + M 1 1 * x 1) ^ 2)) =
      M 0 1 * (s * M 0 0 + t * M 1 1 - r) * (x 0 * v 1 - x 1 * v 0) ^ 2 := by
    rw [hsym] at d1 ⊢
    simp only [bil, hsym]
    linear_combination (M 0 0 * x 0 ^ 2 * v 1 + M 0 1 * x 1 ^ 2 * v 0) * d0 +
      (M 0 1 * x 0 ^ 2 * v 1 + M 1 1 * x 1 ^ 2 * v 0) * d1
  have hvv : 0 < v 0 * v 1 := mul_pos v0 v1
  constructor
  · have : 0 ≤ v 0 * v 1 * (r * bil M x x -
      (s * (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + t * (M 1 0 * x 0 + M 1 1 * x 1) ^ 2)) := by
      rw [hid]; positivity
    linarith [nonneg_of_mul_nonneg_right this hvv]
  · intro hne
    have hne' : x 0 * v 1 - x 1 * v 0 ≠ 0 := sub_ne_zero.2 hne
    have : 0 < v 0 * v 1 * (r * bil M x x -
      (s * (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + t * (M 1 0 * x 0 + M 1 1 * x 1) ^ 2)) := by
      rw [hid]; positivity
    linarith [pos_of_mul_pos_right this hvv.le]

/-- One step of the upper bound of Section 7.2 for `det M > 0`. -/
theorem step_pos {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) (hsym : M 1 0 = M 0 1)
    (hdet : 0 < M.det) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {v u u' : Fin 2 → ℝ}
    (hv : ∀ x, 0 < v x) (hu : ∀ x, 0 < u x) (hu' : ∀ x, 0 < u' x)
    (hev : (diagMat s t * M) *ᵥ v = specRadius (diagMat s t * M) • v)
    (hchain : u = (diagMat s t * M) *ᵥ u') :
    Real.log (bil M u u) ≤ 2 * Real.log (specRadius (diagMat s t * M)) + Real.log (bil M u' u') ∧
      (¬ (u 0 * v 1 = u 1 * v 0 ∧ u' 0 * v 1 = u' 1 * v 0) →
        Real.log (bil M u u) <
          2 * Real.log (specRadius (diagMat s t * M)) + Real.log (bil M u' u')) := by
  have hr := (hM.diagMat_mul hs ht).specRadius_pos
  have c0 := (diag_mulVec M s t u').1
  have c1 := (diag_mulVec M s t u').2
  rw [← hchain] at c0 c1
  have R1 := rayleigh_pos hM hsym hdet hs ht hv hev u
  have R2 := rayleigh_pos hM hsym hdet hs ht hv hev u'
  set r := specRadius (diagMat s t * M)
  have hU := bil_pos hM hu hu
  have hU' := bil_pos hM hu' hu'
  have m0 := hM.mulVec_pos hu 0
  have m1 := hM.mulVec_pos hu 1
  have n0 := hM.mulVec_pos hu' 0
  have n1 := hM.mulVec_pos hu' 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at m0 m1 n0 n1
  set x0 := M 0 0 * u 0 + M 0 1 * u 1
  set x1 := M 1 0 * u 0 + M 1 1 * u 1
  set y0 := M 0 0 * u' 0 + M 0 1 * u' 1
  set y1 := M 1 0 * u' 0 + M 1 1 * u' 1
  have hB : bil M u u = s * (y0 * x0) + t * (y1 * x1) := by
    show u 0 * x0 + u 1 * x1 = _
    rw [c0, c1]; ring
  have hCS : bil M u u ^ 2 ≤ (s * x0 ^ 2 + t * x1 ^ 2) * (s * y0 ^ 2 + t * y1 ^ 2) := by
    rw [hB]
    nlinarith [mul_nonneg (mul_pos hs ht).le (sq_nonneg (x0 * y1 - x1 * y0))]
  have qx : 0 < s * x0 ^ 2 + t * x1 ^ 2 := by positivity
  have qy : 0 < s * y0 ^ 2 + t * y1 ^ 2 := by positivity
  have hlog : Real.log (r ^ 2 * bil M u' u') = 2 * Real.log r + Real.log (bil M u' u') := by
    rw [Real.log_mul (by positivity) hU'.ne', Real.log_pow]; norm_num
  constructor
  · rw [← hlog]
    apply Real.log_le_log hU
    have h2 := mul_le_mul R1.1 R2.1 qy.le (by positivity)
    have h3 : bil M u u * bil M u u ≤ bil M u u * (r ^ 2 * bil M u' u') :=
      calc bil M u u * bil M u u = bil M u u ^ 2 := by ring
        _ ≤ _ := hCS
        _ ≤ _ := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hU
  · intro hne
    rw [← hlog]
    apply Real.log_lt_log hU
    have h2 : (s * x0 ^ 2 + t * x1 ^ 2) * (s * y0 ^ 2 + t * y1 ^ 2) <
        (r * bil M u u) * (r * bil M u' u') := by
      by_cases h : u 0 * v 1 = u 1 * v 0
      · exact mul_lt_mul' R1.1 (R2.2 fun h' => hne ⟨h, h'⟩) qy.le (by positivity)
      · exact mul_lt_mul (R1.2 h) R2.1 qy (by positivity)
    have h3 : bil M u u * bil M u u < bil M u u * (r ^ 2 * bil M u' u') :=
      calc bil M u u * bil M u u = bil M u u ^ 2 := by ring
        _ ≤ _ := hCS
        _ < _ := h2
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h3 hU.le

/-- Lemma 7.1, in the form that is used: parallel eigenvectors force equal ratios. -/
theorem ratio_eq_of_parallel {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M)
    {s t s' t' r r' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hr : 0 < r)
    (hr' : 0 < r') {v v' : Fin 2 → ℝ} (hv : ∀ x, 0 < v x) (hv' : ∀ x, 0 < v' x)
    (hev : (diagMat s t * M) *ᵥ v = r • v) (hev' : (diagMat s' t' * M) *ᵥ v' = r' • v')
    (hpar : v 0 * v' 1 = v 1 * v' 0) : t / s = t' / s' := by
  have d0 := (diag_mulVec M s t v).1
  have d1 := (diag_mulVec M s t v).2
  have e0 := (diag_mulVec M s' t' v').1
  have e1 := (diag_mulVec M s' t' v').2
  rw [hev] at d0 d1
  rw [hev'] at e0 e1
  simp only [Pi.smul_apply, smul_eq_mul] at d0 d1 e0 e1
  have v0 := hv 0
  have v1 := hv 1
  have w0 := hv' 0
  have w1 := hv' 1
  obtain ⟨c, hc, h0, h1⟩ : ∃ c : ℝ, 0 < c ∧ v' 0 = c * v 0 ∧ v' 1 = c * v 1 :=
    ⟨v' 0 / v 0, div_pos w0 v0, by field_simp, by field_simp; linarith⟩
  have m0 := hM.mulVec_pos hv 0
  have m1 := hM.mulVec_pos hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at m0 m1
  rw [h0, h1] at e0 e1
  set x0 := M 0 0 * v 0 + M 0 1 * v 1 with hx0
  set x1 := M 1 0 * v 0 + M 1 1 * v 1 with hx1
  have e0' : r' * v 0 = s' * x0 := mul_left_cancel₀ hc.ne' (by rw [hx0]; linear_combination e0)
  have e1' : r' * v 1 = t' * x1 := mul_left_cancel₀ hc.ne' (by rw [hx1]; linear_combination e1)
  have f1 : t = r * v 1 / x1 := by rw [d1]; field_simp
  have f0 : s = r * v 0 / x0 := by rw [d0]; field_simp
  have g1 : t' = r' * v 1 / x1 := by rw [e1']; field_simp
  have g0 : s' = r' * v 0 / x0 := by rw [e0']; field_simp
  rw [f1, f0, g1, g0]
  field_simp

/-- A positive eigenvector chosen as a function of the diagonal entries. -/
theorem exists_eigen {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) :
    ∃ V : ℝ → ℝ → Fin 2 → ℝ, ∀ s t, 0 < s → 0 < t → (∀ x, 0 < V s t x) ∧
      (diagMat s t * M) *ᵥ V s t = specRadius (diagMat s t * M) • V s t := by
  have h : ∀ s t : ℝ, ∃ v : Fin 2 → ℝ, 0 < s → 0 < t → (∀ x, 0 < v x) ∧
      (diagMat s t * M) *ᵥ v = specRadius (diagMat s t * M) • v := by
    intro s t
    by_cases h : 0 < s ∧ 0 < t
    · have hA := hM.diagMat_mul h.1 h.2
      obtain ⟨v, hv⟩ := exists_right _ hA.nonneg hA.off01 hA.off10
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose V hV using h
  exact ⟨V, hV⟩

theorem const_of_step {f : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, f k = f (k + 1)) : ∀ k ≤ n, f k = f 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro hk; rw [← h k (by omega), ih (by omega)]

section Compare

variable {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) (hsym : M 1 0 = M 0 1)
  (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (n : ℕ) (hn : 0 < n)
  (hsn : s n = s 0) (htn : t n = t 0)

include hM hsym hs ht hn hsn htn

/-- Section 7.2 for `det M < 0`. -/
theorem sum_log_le_of_det_neg (hdet : M.det < 0) :
    ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M)) ≤
        Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)) ∧
      ((∃ j ≤ n, ∃ k ≤ n, t j / s j ≠ t k / s k) →
        ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M)) <
          Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n))) := by
  have hA : ∀ k, Ty i (diagMat (s k) (t k) * M) := fun k => hM.diagMat_mul (hs k) (ht k)
  obtain ⟨u, -, hu, -, hchain, -, hu0, -⟩ := exists_chain _ n hn fun k _ => hA k
  obtain ⟨V, hV⟩ := exists_eigen hM
  set R := specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)
  have hun := hu n le_rfl
  have hR : 0 < R := by
    have h := hu 0 (Nat.zero_le _) 0
    rw [hu0] at h
    exact pos_of_mul_pos_left h (hun 0).le
  have hstep := fun k (hk : k < n) => step_neg hM hsym hdet (hs k) (ht k) (hA k).specRadius_pos
    (hV _ _ (hs k) (ht k)).1 (hV _ _ (hs (k + 1)) (ht (k + 1))).1 (hu k hk.le)
    (hu (k + 1) hk) (hV _ _ (hs k) (ht k)).2 (hchain k hk)
  have hv0 := (hV _ _ (hs 0) (ht 0)).1
  have hends : psi M (V (s 0) (t 0)) (u 0) = 2 * Real.log R + psi M (V (s n) (t n)) (u n) := by
    have hl : ∀ x, Real.log (u 0 x) = Real.log R + Real.log (u n x) := fun x => by
      rw [hu0, Pi.smul_apply, smul_eq_mul, Real.log_mul hR.ne' (hun x).ne']
    have hN := bil_pos hM hv0 hv0
    have hsum : V (s 0) (t 0) 0 * (M 0 0 * V (s 0) (t 0) 0 + M 0 1 * V (s 0) (t 0) 1) /
          bil M (V (s 0) (t 0)) (V (s 0) (t 0)) +
        V (s 0) (t 0) 1 * (M 1 0 * V (s 0) (t 0) 0 + M 1 1 * V (s 0) (t 0) 1) /
          bil M (V (s 0) (t 0)) (V (s 0) (t 0)) = 1 := by
      rw [← add_div]; exact div_self hN.ne'
    rw [hsn, htn]
    simp only [psi, hl]
    linear_combination (2 * Real.log R) * hsum
  have htel := Finset.sum_range_sub' (fun k => psi M (V (s k) (t k)) (u k)) n
  have hsumeq : ∑ k ∈ Finset.range n, (psi M (V (s k) (t k)) (u k) -
      psi M (V (s (k + 1)) (t (k + 1))) (u (k + 1)) -
      2 * Real.log (specRadius (diagMat (s k) (t k) * M))) =
      2 * Real.log R -
        2 * ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M)) := by
    rw [Finset.sum_sub_distrib, htel, ← Finset.mul_sum]
    linarith
  have hterm : ∀ k ∈ Finset.range n, 0 ≤ psi M (V (s k) (t k)) (u k) -
      psi M (V (s (k + 1)) (t (k + 1))) (u (k + 1)) -
      2 * Real.log (specRadius (diagMat (s k) (t k) * M)) := fun k hk => by
    linarith [(hstep k (Finset.mem_range.1 hk)).1]
  constructor
  · linarith [Finset.sum_nonneg hterm]
  · rintro ⟨j, hj, k, hk, hne⟩
    have hex : ∃ k ∈ Finset.range n, 0 < psi M (V (s k) (t k)) (u k) -
        psi M (V (s (k + 1)) (t (k + 1))) (u (k + 1)) -
        2 * Real.log (specRadius (diagMat (s k) (t k) * M)) := by
      by_contra hc
      push Not at hc
      apply hne
      have := const_of_step (f := fun k => t k / s k) (n := n) fun k hk => by
        apply ratio_eq_of_parallel hM (hs k) (hs (k + 1)) (hA k).specRadius_pos
          (hA (k + 1)).specRadius_pos (hV _ _ (hs k) (ht k)).1
          (hV _ _ (hs (k + 1)) (ht (k + 1))).1 (hV _ _ (hs k) (ht k)).2
          (hV _ _ (hs (k + 1)) (ht (k + 1))).2
        by_contra hp
        linarith [(hstep k hk).2 hp, hc k (Finset.mem_range.2 hk)]
      exact (this j hj).trans (this k hk).symm
    linarith [Finset.sum_pos' hterm hex]

/-- Section 7.2 for `det M > 0`. -/
theorem log_le_sum_of_det_pos (hdet : 0 < M.det) :
    Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)) ≤
        ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M)) ∧
      ((∃ j ≤ n, ∃ k ≤ n, t j / s j ≠ t k / s k) →
        Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)) <
          ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M))) := by
  have hA : ∀ k, Ty i (diagMat (s k) (t k) * M) := fun k => hM.diagMat_mul (hs k) (ht k)
  obtain ⟨u, -, hu, -, hchain, -, hu0, -⟩ := exists_chain _ n hn fun k _ => hA k
  obtain ⟨V, hV⟩ := exists_eigen hM
  set R := specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)
  have hun := hu n le_rfl
  have hR : 0 < R := by
    have h := hu 0 (Nat.zero_le _) 0
    rw [hu0] at h
    exact pos_of_mul_pos_left h (hun 0).le
  have hstep := fun k (hk : k < n) => step_pos hM hsym hdet (hs k) (ht k)
    (hV _ _ (hs k) (ht k)).1 (hu k hk.le) (hu (k + 1) hk) (hV _ _ (hs k) (ht k)).2 (hchain k hk)
  have hends : Real.log (bil M (u 0) (u 0)) = 2 * Real.log R + Real.log (bil M (u n) (u n)) := by
    have hN := bil_pos hM hun hun
    rw [show bil M (u 0) (u 0) = R ^ 2 * bil M (u n) (u n) by
      rw [hu0]; simp only [bil, Pi.smul_apply, smul_eq_mul]; ring,
      Real.log_mul (by positivity) hN.ne', Real.log_pow]
    norm_num
  have htel := Finset.sum_range_sub' (fun k => Real.log (bil M (u k) (u k))) n
  have hsumeq : ∑ k ∈ Finset.range n,
      (2 * Real.log (specRadius (diagMat (s k) (t k) * M)) -
        (Real.log (bil M (u k) (u k)) - Real.log (bil M (u (k + 1)) (u (k + 1))))) =
      2 * ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M)) -
        2 * Real.log R := by
    rw [Finset.sum_sub_distrib, htel, ← Finset.mul_sum]
    linarith
  have hterm : ∀ k ∈ Finset.range n,
      0 ≤ 2 * Real.log (specRadius (diagMat (s k) (t k) * M)) -
        (Real.log (bil M (u k) (u k)) - Real.log (bil M (u (k + 1)) (u (k + 1)))) := fun k hk => by
    linarith [(hstep k (Finset.mem_range.1 hk)).1]
  constructor
  · linarith [Finset.sum_nonneg hterm]
  · rintro ⟨j, hj, k, hk, hne⟩
    have hex : ∃ k ∈ Finset.range n,
        0 < 2 * Real.log (specRadius (diagMat (s k) (t k) * M)) -
          (Real.log (bil M (u k) (u k)) - Real.log (bil M (u (k + 1)) (u (k + 1)))) := by
      by_contra hc
      push Not at hc
      have hpar : ∀ k < n, u k 0 * V (s k) (t k) 1 = u k 1 * V (s k) (t k) 0 ∧
          u (k + 1) 0 * V (s k) (t k) 1 = u (k + 1) 1 * V (s k) (t k) 0 := by
        intro k hk
        by_contra hp
        linarith [(hstep k hk).2 hp, hc k (Finset.mem_range.2 hk)]
      have hpar' : ∀ k ≤ n, u k 0 * V (s k) (t k) 1 = u k 1 * V (s k) (t k) 0 := by
        intro k hk
        rcases hk.lt_or_eq with h | h
        · exact (hpar k h).1
        · subst h
          have := (hpar 0 hn).1
          rw [hu0] at this
          simp only [Pi.smul_apply, smul_eq_mul] at this
          rw [hsn, htn]
          exact mul_left_cancel₀ hR.ne' (by linarith)
      apply hne
      have := const_of_step (f := fun k => t k / s k) (n := n) fun k hk => by
        apply ratio_eq_of_parallel hM (hs k) (hs (k + 1)) (hA k).specRadius_pos
          (hA (k + 1)).specRadius_pos (hV _ _ (hs k) (ht k)).1
          (hV _ _ (hs (k + 1)) (ht (k + 1))).1 (hV _ _ (hs k) (ht k)).2
          (hV _ _ (hs (k + 1)) (ht (k + 1))).2
        have h1 := (hpar k hk).2
        have h2 := hpar' (k + 1) hk
        have p0 := hu (k + 1) hk 0
        apply mul_left_cancel₀ p0.ne'
        linear_combination (V (s k) (t k) 0) * h2 - (V (s (k + 1)) (t (k + 1)) 0) * h1
      exact (this j hj).trans (this k hk).symm
    linarith [Finset.sum_pos' hterm hex]

end Compare

/-- Lemma 7.2: with equal ratios all factors have a common eigenvector. -/
theorem log_eq_sum_of_ratio_eq {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M)
    (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (n : ℕ) (hn : 0 < n)
    (hrat : ∀ k < n, t k / s k = t 0 / s 0) :
    Real.log (specRadius (seg (fun k => diagMat (s k) (t k) * M) 0 n)) =
      ∑ k ∈ Finset.range n, Real.log (specRadius (diagMat (s k) (t k) * M)) := by
  have hA : ∀ k, Ty i (diagMat (s k) (t k) * M) := fun k => hM.diagMat_mul (hs k) (ht k)
  obtain ⟨V, hV⟩ := exists_eigen hM
  obtain ⟨hv, hev⟩ := hV _ _ (hs 0) (ht 0)
  set v := V (s 0) (t 0)
  have hk : ∀ k < n, (diagMat (s k) (t k) * M) *ᵥ v =
      specRadius (diagMat (s k) (t k) * M) • v := by
    intro k hk
    have h : (diagMat (s k) (t k) * M) *ᵥ v =
        (s k / s 0 * specRadius (diagMat (s 0) (t 0) * M)) • v := by
      have hm : diagMat (s k) (t k) * M = (s k / s 0) • (diagMat (s 0) (t 0) * M) := by
        have h0 := (hs 0).ne'
        have h1 := (hs k).ne'
        have := hrat k hk
        rw [div_eq_div_iff h1 h0] at this
        ext a b
        rw [Matrix.smul_apply, smul_eq_mul]
        fin_cases a
        · simp only [Fin.zero_eta, diagMat_mul_zero]; field_simp
        · simp only [Fin.mk_one, diagMat_mul_one]; field_simp
          linear_combination (M 1 b) * this
      rw [hm, Matrix.smul_mulVec, hev, smul_smul]
    rw [specRadius_eq_of_eigen _ (hA k).nonneg v hv _ h]
    exact h
  have hseg : ∀ m ≤ n, seg (fun k => diagMat (s k) (t k) * M) 0 m *ᵥ v =
      (∏ k ∈ Finset.range m, specRadius (diagMat (s k) (t k) * M)) • v := by
    intro m
    induction m with
    | zero => intro _; simp [seg]
    | succ m ih =>
      intro hm
      rw [seg_succ', ← Matrix.mulVec_mulVec, zero_add, hk m (by omega), Matrix.mulVec_smul,
        ih (by omega), smul_smul, Finset.prod_range_succ, mul_comm]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [specRadius_eq_of_eigen _ (seg_ty _ (m + 1) (fun k _ => hA k) m 0 (by omega)).nonneg v hv _
    (hseg (m + 1) le_rfl), Real.log_prod fun k _ => (hA k).specRadius_pos.ne']

end SignDetDecidesCyclicOrderMaximizesSpectral
