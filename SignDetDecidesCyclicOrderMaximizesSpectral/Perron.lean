/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.Basic

/-!
# Spectral radius and Perron vectors of nonnegative 2 by 2 matrices

For nonnegative 2 by 2 matrices the spectral radius is a function of the trace and the determinant,
strictly increasing in the trace when the determinant is fixed. A positive eigenvector belongs to the
spectral radius. A nonnegative matrix with positive off-diagonal entries has positive right and left
eigenvectors for the spectral radius.

`Ty i X` says that `X` is nonnegative, has positive off-diagonal entries and a positive diagonal entry
at `i`. Products of two or more matrices with `Ty i`, for one `i`, have all entries positive. For a cyclic product
of `n ≥ 1` such matrices, `exists_chain` gives positive vectors that the factors carry one to the next.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

theorem trace_nonneg' (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) : 0 ≤ X.trace := by
  rw [Matrix.trace_fin_two]; exact add_nonneg (h 0 0) (h 1 1)

/-- Fact 0.1, used below as the quadratic equation for the spectral radius. -/
theorem specRadius_root (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) :
    specRadius X ^ 2 - X.trace * specRadius X + X.det = 0 := by
  have hs := Real.sq_sqrt (disc_nonneg X h)
  rw [specRadius_eq X h]
  linear_combination (1 / 4) * hs

/-- Fact 0.1: the spectral radius is the larger of the two roots. -/
theorem trace_le_two_mul (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) :
    X.trace ≤ 2 * specRadius X := by
  have hs := Real.sqrt_nonneg (X.trace ^ 2 - 4 * X.det)
  rw [specRadius_eq X h]
  linarith

theorem specRadius_nonneg (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) :
    0 ≤ specRadius X := by
  have := trace_le_two_mul X h
  have := trace_nonneg' X h
  linarith

/-- Lemma 1.2 (b), the strict form. -/
theorem specRadius_lt (X Y : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hd : X.det = Y.det) (ht : X.trace < Y.trace) :
    specRadius X < specRadius Y := by
  rw [specRadius_eq X hX, specRadius_eq Y hY, hd]
  have h0 := trace_nonneg' X hX
  have : √(X.trace ^ 2 - 4 * Y.det) ≤ √(Y.trace ^ 2 - 4 * Y.det) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem specRadius_congr (X Y : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hd : X.det = Y.det) (ht : X.trace = Y.trace) :
    specRadius X = specRadius Y := by
  rw [specRadius_eq X hX, specRadius_eq Y hY, hd, ht]

/-- Lemma 1.2 (b) as an equivalence. -/
theorem specRadius_le_iff (X Y : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hd : X.det = Y.det) :
    specRadius X ≤ specRadius Y ↔ X.trace ≤ Y.trace := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_le.2 (specRadius_lt Y X hY hX hd.symm (not_le.1 hc)))
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (specRadius_lt X Y hX hY hd h).le
    · exact (specRadius_congr X Y hX hY hd h).le

/-- Used to recognise the spectral radius from a positive eigenvector. -/
theorem specRadius_eq_of_eigen (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 < u i) (r : ℝ) (h : X *ᵥ u = r • u) : specRadius X = r := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have u0 := hu 0
  have u1 := hu 1
  have a0 : X 0 0 ≤ r := by
    by_contra hc
    nlinarith [mul_nonneg (hX 0 1) u1.le, mul_pos (sub_pos.2 (not_le.1 hc)) u0]
  have a1 : X 1 1 ≤ r := by
    by_contra hc
    nlinarith [mul_nonneg (hX 1 0) u0.le, mul_pos (sub_pos.2 (not_le.1 hc)) u1]
  have hroot : (r - X 0 0) * (r - X 1 1) = X 0 1 * X 1 0 := by
    have : ((r - X 0 0) * (r - X 1 1) - X 0 1 * X 1 0) * (u 0 * u 1) = 0 := by
      linear_combination (-(r - X 1 1) * u 1) * h0 - X 0 1 * u 1 * h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (by positivity)
  have hr := specRadius_root X hX
  have ht := trace_le_two_mul X hX
  rw [Matrix.trace_fin_two] at hr ht
  rw [Matrix.det_fin_two] at hr
  have hfac : (specRadius X - r) * (specRadius X + r - (X 0 0 + X 1 1)) = 0 := by
    linear_combination hr - hroot
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · have : specRadius X = X 0 0 + X 1 1 - r := by linarith
    linarith

/-- Fact 0.2, the right eigenvector. -/
theorem exists_right (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j) (h01 : 0 < X 0 1)
    (h10 : 0 < X 1 0) : ∃ u : Fin 2 → ℝ, (∀ i, 0 < u i) ∧ X *ᵥ u = specRadius X • u := by
  have hr := specRadius_root X hX
  have ht := trace_le_two_mul X hX
  rw [Matrix.trace_fin_two] at hr ht
  rw [Matrix.det_fin_two] at hr
  have hp := mul_pos h01 h10
  have h : (specRadius X - X 0 0) * (specRadius X - X 1 1) = X 0 1 * X 1 0 := by
    linear_combination hr
  have hgt : 0 < specRadius X - X 0 0 := by
    by_contra hc
    have : 0 ≤ specRadius X - X 1 1 := by linarith
    nlinarith
  refine ⟨![X 0 1, specRadius X - X 0 0], ?_, ?_⟩
  · intro i; fin_cases i
    · exact h01
    · exact hgt
  · ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -h

theorem specRadius_transpose (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j) :
    specRadius Xᵀ = specRadius X :=
  specRadius_congr _ _ (fun i j => hX j i) hX (Matrix.det_transpose X) (Matrix.trace_transpose X)

/-- Fact 0.2, the left eigenvector. -/
theorem exists_left (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : ∀ i j, 0 ≤ X i j) (h01 : 0 < X 0 1)
    (h10 : 0 < X 1 0) : ∃ l : Fin 2 → ℝ, (∀ i, 0 < l i) ∧ l ᵥ* X = specRadius X • l := by
  obtain ⟨l, hl, h⟩ := exists_right Xᵀ (fun i j => hX j i) h10 h01
  refine ⟨l, hl, ?_⟩
  rw [specRadius_transpose X hX, Matrix.mulVec_transpose] at h
  exact h

/-- A form of the type of Definition 0.3: nonnegative entries, positive off-diagonal entries, and a
positive diagonal entry at the chosen place `i`. The other diagonal entry may be zero or positive. -/
structure Ty (i : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ X a b
  off01 : 0 < X 0 1
  off10 : 0 < X 1 0
  diag : 0 < X i i

/-- Fact 0.4, first claim. -/
theorem Ty.mul_pos {i : Fin 2} {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i X) (hY : Ty i Y) :
    ∀ a b, 0 < (X * Y) a b := by
  have x := hX.nonneg
  have y := hY.nonneg
  have := hX.off01
  have := hX.off10
  have := hY.off01
  have := hY.off10
  have dx := hX.diag
  have dy := hY.diag
  intro a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have q1 := mul_nonneg (x a 0) (y 0 b)
  have q2 := mul_nonneg (x a 1) (y 1 b)
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at dx dy q1 q2 ⊢
  all_goals
    first
      | exact add_pos_of_pos_of_nonneg (by positivity) q2
      | exact add_pos_of_nonneg_of_pos q1 (by positivity)

theorem Ty.of_pos (i : Fin 2) {X : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ a b, 0 < X a b) : Ty i X :=
  ⟨fun a b => (h a b).le, h 0 1, h 1 0, h i i⟩

theorem Ty.mul {i : Fin 2} {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i X) (hY : Ty i Y) :
    Ty i (X * Y) := .of_pos i (hX.mul_pos hY)

theorem Ty.mulVec_pos {i : Fin 2} {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i X) {u : Fin 2 → ℝ}
    (hu : ∀ a, 0 < u a) : ∀ a, 0 < (X *ᵥ u) a := by
  have x := hX.nonneg
  have h1 := hX.off01
  have h2 := hX.off10
  intro a
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases a
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (x 0 0) (hu 0).le) (_root_.mul_pos h1 (hu 1))
  · exact add_pos_of_pos_of_nonneg (_root_.mul_pos h2 (hu 0)) (mul_nonneg (x 1 1) (hu 1).le)

theorem Ty.vecMul_pos {i : Fin 2} {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i X) {u : Fin 2 → ℝ}
    (hu : ∀ a, 0 < u a) : ∀ a, 0 < (u ᵥ* X) a := by
  have x := hX.nonneg
  have h1 := hX.off01
  have h2 := hX.off10
  intro a
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases a
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hu 0).le (x 0 0)) (_root_.mul_pos (hu 1) h2)
  · exact add_pos_of_pos_of_nonneg (_root_.mul_pos (hu 0) h1) (mul_nonneg (hu 1).le (x 1 1))

theorem Ty.specRadius_pos {i : Fin 2} {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i X) :
    0 < specRadius X := by
  obtain ⟨u, hu, h⟩ := exists_right X hX.nonneg hX.off01 hX.off10
  have h0 := hX.mulVec_pos hu 0
  rw [h] at h0
  exact pos_of_mul_pos_left h0 (hu 0).le

/-- Multiplying by a positive diagonal matrix on the left keeps the type. -/
theorem Ty.diagMat_mul {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : Ty i (diagMat s t * M) := by
  have x := hM.nonneg
  have h1 := hM.off01
  have h2 := hM.off10
  have h3 := hM.diag
  refine ⟨fun a b => ?_, ?_, ?_, ?_⟩
  · have := x 0 b
    have := x 1 b
    fin_cases a <;> simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two] <;> positivity
  · simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two]; positivity
  · simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two]; positivity
  · fin_cases i <;> simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two] at h3 ⊢ <;> positivity

/-- The product `A_k A_{k+1} ⋯ A_{k+m-1}`. -/
def seg (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | _, 0 => 1
  | k, m + 1 => A k * seg A (k + 1) m

theorem seg_succ' (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (k m : ℕ) :
    seg A k (m + 1) = seg A k m * A (k + m) := by
  induction m generalizing k with
  | zero => simp [seg]
  | succ m ih =>
    rw [seg, ih (k + 1), seg, mul_assoc]
    congr 3; omega

theorem ofFn_prod_eq_seg (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n k : ℕ) :
    (List.ofFn fun i : Fin n => A (k + i)).prod = seg A k n := by
  induction n generalizing k with
  | zero => simp [seg]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, seg, ← ih (k + 1)]
    congr 3
    ext i : 1
    simp only [Fin.val_succ]
    congr 1; omega

theorem seg_ty {i : Fin 2} (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (hA : ∀ k < n, Ty i (A k))
    (m : ℕ) : ∀ k, k + (m + 1) ≤ n → Ty i (seg A k (m + 1)) := by
  induction m with
  | zero => intro k hk; simpa [seg] using hA k (by omega)
  | succ m ih => intro k hk; exact (hA k (by omega)).mul (ih (k + 1) (by omega))

/-- The vectors `u_k` in the proof of Proposition 2.1, normalised so that `u_k = A_k u_{k+1}` for all
`k < n`, together with the row vectors `l_{k+1} = l_k A_k`. -/
theorem exists_chain {i : Fin 2} (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (hn : 0 < n)
    (hA : ∀ k < n, Ty i (A k)) :
    ∃ u l : ℕ → Fin 2 → ℝ, (∀ k ≤ n, ∀ x, 0 < u k x) ∧ (∀ k ≤ n, ∀ x, 0 < l k x) ∧
      (∀ k < n, u k = A k *ᵥ u (k + 1)) ∧ (∀ k < n, l (k + 1) = l k ᵥ* A k) ∧
      u 0 = specRadius (seg A 0 n) • u n ∧ l n = specRadius (seg A 0 n) • l 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : Ty i (seg A 0 (m + 1)) := seg_ty A _ hA m 0 (by omega)
  obtain ⟨u, hu, hue⟩ := exists_right _ hX.nonneg hX.off01 hX.off10
  obtain ⟨l, hl, hle⟩ := exists_left _ hX.nonneg hX.off01 hX.off10
  refine ⟨fun k => seg A k (m + 1 - k) *ᵥ u, fun k => l ᵥ* seg A 0 k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · have : m + 1 - k = (m - k) + 1 := by omega
      simp only [this]
      exact (seg_ty A (m + 1) hA (m - k) k (by omega)).mulVec_pos hu
    · have : k = m + 1 := by omega
      subst this
      simpa [seg] using hu
  · intro k hk
    rcases k with _ | k
    · simpa [seg] using hl
    · exact (seg_ty A (m + 1) hA k 0 (by omega)).vecMul_pos hl
  · intro k hk
    have : m + 1 - k = (m + 1 - (k + 1)) + 1 := by omega
    simp only [this, seg, Matrix.mulVec_mulVec]
  · intro k hk
    simp only [seg_succ', Matrix.vecMul_vecMul, zero_add]
  · simpa [seg] using hue
  · simpa [seg] using hle

end SignDetDecidesCyclicOrderMaximizesSpectral
