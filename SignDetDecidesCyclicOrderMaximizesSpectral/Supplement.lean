/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.PartD

/-!
# Side statements of the written proof

Statements that the written proof makes along the way and that the proofs of Parts A to D here do not use:

* for a real 2 by 2 matrix with nonnegative entries, bounds of the spectral radius by the entries;
* for a nonnegative `M`, `n ≥ 1` and positive `s_i, t_i`, the trace and the spectral radius of a cyclic
  product do not change when the arrangement is rotated by one place or reversed;
* for a family (B1) or (B2) with the hypotheses `IsValid` and a word of `L ≥ 1` letters, whether the word
  is realizable does not change under rotation or reversal;
* for a family (B1) or (B2), with any natural coefficients, the matrix `Q = 2^S P` of a word is the image
  of an integer matrix;
* for a family with the hypotheses `IsValid` and with `det M < 0`, a finite set `K` of its letters and a rational frequency vector on
  `K` with positive weights, the number `M(μ)` is the same for all rankings of `K` by `t/s`;
* for `a, b ≥ 1` with `a + b` odd, `θ(a, b)` lies strictly between `j` and `j + 1`, where
  `j = ⌊log₂(a + b)⌋`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

/-- The second part of Fact 0.1. -/
theorem specRadius_entry_bounds (X : Matrix (Fin 2) (Fin 2) ℝ) (h : ∀ i j, 0 ≤ X i j) :
    (∀ i, X i i ≤ specRadius X) ∧ (∀ c, (∀ i j, c ≤ X i j) → 2 * c ≤ specRadius X) ∧
      ∀ c, (∀ i j, X i j ≤ c) → specRadius X ≤ 2 * c := by
  have hroot := specRadius_root X h
  have htr := trace_le_two_mul X h
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hroot
  rw [Matrix.trace_fin_two] at htr
  have h01 := h 0 1
  have h10 := h 1 0
  have h00 := h 0 0
  have h11 := h 1 1
  have hoff := mul_nonneg h01 h10
  set r := specRadius X
  have hfac : (r - X 0 0) * (r - X 1 1) = X 0 1 * X 1 0 := by linear_combination hroot
  have d0 : X 0 0 ≤ r := by
    by_contra hc
    nlinarith [mul_neg_of_neg_of_pos (by linarith : r - X 0 0 < 0) (by linarith : 0 < r - X 1 1)]
  have d1 : X 1 1 ≤ r := by
    by_contra hc
    nlinarith [mul_neg_of_neg_of_pos (by linarith : r - X 1 1 < 0) (by linarith : 0 < r - X 0 0)]
  refine ⟨fun i => by fin_cases i <;> assumption, fun c hc => ?_, fun c hc => ?_⟩
  · by_contra hlt
    have c00 := hc 0 0
    have c11 := hc 1 1
    have c01 := hc 0 1
    have c10 := hc 1 0
    have hcpos : 0 < c := by linarith
    have h2 : c * c ≤ X 0 1 * X 1 0 := mul_le_mul c01 c10 hcpos.le h01
    have h3 : (r - X 0 0) * (r - X 1 1) ≤ (r - c) * (r - c) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  · by_contra hlt
    have c00 := hc 0 0
    have c11 := hc 1 1
    have c01 := hc 0 1
    have c10 := hc 1 0
    have hc0 : 0 ≤ c := h00.trans c00
    have h2 : X 0 1 * X 1 0 ≤ c * c := mul_le_mul c01 c10 h10 hc0
    have h3 : (r - c) * (r - c) ≤ (r - X 0 0) * (r - X 1 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith

section Cyclic

variable {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 ≤ M a b) {n : ℕ} [NeZero n] {s t : Fin n → ℝ}
  (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (g : Equiv.Perm (Fin n))

include hM hs ht

/-- Lemma 1.2 (a), rotations. Repeated matrices are allowed, since `s` and `t` are arbitrary. -/
theorem cyclicProduct_rotate :
    (cyclicProduct M s t ((Equiv.addRight 1).trans g)).trace = (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t ((Equiv.addRight 1).trans g)) =
        specRadius (cyclicProduct M s t g) := by
  have htr : (cyclicProduct M s t ((Equiv.addRight 1).trans g)).trace =
      (cyclicProduct M s t g).trace := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
    unfold cyclicProduct
    rw [List.ofFn_succ' , List.ofFn_succ (f := fun k => diagMat (s (g k)) (t (g k)) * M),
      List.concat_eq_append, List.prod_append, List.prod_singleton, List.prod_cons,
      Matrix.trace_mul_comm]
    simp
  exact ⟨htr, specRadius_congr _ _ (cyclicProduct_nonneg s t hs ht hM _)
    (cyclicProduct_nonneg s t hs ht hM _) (by rw [cyclicProduct_det, cyclicProduct_det]) htr⟩

/-- Lemma 1.2 (a), the reversal. -/
theorem cyclicProduct_reverse :
    (cyclicProduct M s t (Fin.revPerm.trans g)).trace = (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t (Fin.revPerm.trans g)) =
        specRadius (cyclicProduct M s t g) := by
  rcases (by have := NeZero.pos n; omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with h | h | h
  · subst h
    rw [Subsingleton.elim (Fin.revPerm.trans g) g]
    exact ⟨rfl, rfl⟩
  · subst h
    have : (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.addRight 1 := by
      ext k; fin_cases k <;> rfl
    rw [this]
    exact cyclicProduct_rotate hM hs ht g
  · exact cycle_determines M hM n h s t hs ht _ _ (neighbours_rev g)

end Cyclic

/-- Section 6: a closed lap may be started at any of its states. -/
theorem realizable_rotate (F : HalvingFamily) {L : ℕ} [NeZero L] (w : Fin L → ℕ × ℕ) (c : Fin L) :
    F.Realizable (fun i => w (i + c)) ↔ F.Realizable w := by
  have key : ∀ (w : Fin L → ℕ × ℕ) (c : Fin L), F.Realizable w → F.Realizable fun i => w (i + c) := by
    rintro w c ⟨N, hN, h⟩
    refine ⟨N, hN, ?_⟩
    cases F with
    | coupled a b e d c₀ f₀ =>
      obtain ⟨x, y, hodd, hstep⟩ := h
      refine ⟨fun i => x (i + c), fun i => y (i + c), fun i => hodd _, fun i => ?_⟩
      have := hstep (i + c)
      rw [add_right_comm] at this
      exact this
    | recurrence a b =>
      obtain ⟨x, hodd, hstep⟩ := h
      refine ⟨fun i => x (i + c), fun i => hodd _, fun i => ?_⟩
      have := hstep (i + c)
      rw [add_right_comm, add_sub_right_comm] at this
      exact this
  refine ⟨fun h => ?_, key w c⟩
  have := key _ (-c) h
  simpa using this

/-- Section 6: the direction in which a cyclic word is read does not matter. -/
theorem realizable_reverse {F : HalvingFamily} (hF : F.IsValid) {L : ℕ} [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : ∀ i, F.IsLetter (w i)) :
    F.Realizable (fun i => w (Fin.rev i)) ↔ F.Realizable w := by
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  rw [realizable_iff hF w hw, realizable_iff hF _ fun i => hw _]
  have h1 := wordMatrix_comp F.matrix w Fin.revPerm
  have h2 := wordMatrix_eq_cyclic F.matrix w
  have h3 := cyclicProduct_reverse hM.nonneg (s := fun i => (1 / 2) ^ (w i).1)
    (t := fun i => (1 / 2) ^ (w i).2) (fun i => by positivity) (fun i => by positivity) Fin.revPerm
  have h4 : (fun i => w (Fin.rev i)) = w ∘ (Fin.revPerm : Equiv.Perm (Fin L)) := rfl
  rw [h4, h1, h2, h3.2]

/-- Section 6, the remark that `Q = 2^S P` is an integer matrix. -/
theorem exists_integer_matrix (F : HalvingFamily) {L : ℕ} (w : Fin L → ℕ × ℕ) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ,
      (2 : ℝ) ^ totalHalvings w • wordMatrix F.matrix w = Q.map (Int.cast : ℤ → ℝ) := by
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Fin 2) (Fin 2) ℤ, F.matrix = M'.map (Int.cast : ℤ → ℝ) := by
    cases F with
    | coupled a b e d c₀ f₀ =>
      exact ⟨!![(a : ℤ), b; e, d], by ext i j; fin_cases i <;> fin_cases j <;>
        simp [HalvingFamily.matrix]⟩
    | recurrence a b =>
      exact ⟨!![(a : ℤ), b; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;>
        simp [HalvingFamily.matrix]⟩
  have hletter : ∀ k : ℕ × ℕ, (2 : ℝ) ^ (k.1 + k.2) • letterMatrix k =
      (!![(2 : ℤ) ^ k.2, 0; 0, 2 ^ k.1]).map (Int.cast : ℤ → ℝ) := by
    intro k
    have h (n : ℕ) : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h1 := h k.1
    have h2 := h k.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [letterMatrix, diagMat, pow_add]
    all_goals field_simp
  have key : ∀ l : List (ℕ × ℕ), ∃ Q : Matrix (Fin 2) (Fin 2) ℤ,
      (2 : ℝ) ^ (l.map fun k => k.1 + k.2).sum •
        (l.map fun k => letterMatrix k * F.matrix).reverse.prod = Q.map (Int.cast : ℤ → ℝ) := by
    intro l
    induction l with
    | nil => exact ⟨1, by simp [Matrix.map_one]⟩
    | cons k l ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨Q * (!![(2 : ℤ) ^ k.2, 0; 0, 2 ^ k.1] * M'), ?_⟩
      have hmul (A B : Matrix (Fin 2) (Fin 2) ℤ) : (A * B).map (Int.cast : ℤ → ℝ) =
          A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
        Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [hmul, hmul, ← hQ, ← hletter, ← hM', List.map_cons, List.sum_cons, List.map_cons,
        List.reverse_cons, List.prod_append, List.prod_singleton, pow_add _ (k.1 + k.2)]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (2 ^ (k.1 + k.2))]
  obtain ⟨Q, hQ⟩ := key (List.ofFn w)
  refine ⟨Q, ?_⟩
  have hS : (List.map (fun k : ℕ × ℕ => k.1 + k.2) (List.ofFn w)).sum = totalHalvings w := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [← hQ, wordMatrix_eq_map, hS]

/-- The second claim of Lemma 7.6, for `det M < 0`, the case in which `M(μ)` is used. -/
theorem upperRate_eq_of_ranking (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
    (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ) (hdet : F.matrix.det < 0)
    (ks ks' : List (ℕ × ℕ)) (hks : IsRanking K ks) (hks' : IsRanking K ks') :
    upperRate F.matrix μ ks = upperRate F.matrix μ ks' := by
  obtain ⟨h1, h2, -⟩ := partC_neg F hF K hK μ hμ ks hks hdet
  obtain ⟨h1', h2', -⟩ := partC_neg F hF K hK μ hμ ks' hks' hdet
  have hadm := admissible_mul hμ 1
  have hpos : 0 < 1 * ∏ k ∈ K, (μ k).den :=
    Nat.mul_pos one_pos (Finset.prod_pos fun k _ => (μ k).den_pos)
  obtain ⟨w, hw, -, -⟩ := exists_quantile_word hμ hks hpos hadm
  have : NeZero (1 * ∏ k ∈ K, (μ k).den) := ⟨hpos.ne'⟩
  have hle := (h1 _ w hw).1.trans (h1 _ w hw).2.1
  have hle' := (h1' _ w hw).1.trans (h1' _ w hw).2.1
  have heq := h2.symm.trans h2'
  apply le_antisymm
  · exact ((Set.ext_iff.1 heq _).1 (Set.right_mem_Icc.2 hle)).2
  · exact ((Set.ext_iff.1 heq _).2 (Set.right_mem_Icc.2 hle')).2

/-- Section 8: the place of `θ(a, b)`. -/
theorem halvingFloor_mem {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)) :
    (⌊Real.logb 2 ((a : ℝ) + b)⌋₊ : ℝ) < halvingFloor a b ∧
      halvingFloor a b < ⌊Real.logb 2 ((a : ℝ) + b)⌋₊ + 1 := by
  obtain ⟨-, h1, h2⟩ := floor_spec ha hb hab
  have r1 := (rate_sign ha hb _).1 h1
  have r2 := (rate_sign ha hb _).2 h2
  unfold halvingFloor
  dsimp only
  constructor
  · have := div_pos r1 (sub_pos.2 (r2.trans r1))
    linarith
  · rw [add_lt_add_iff_left, div_lt_one (sub_pos.2 (r2.trans r1))]
    linarith

end SignDetDecidesCyclicOrderMaximizesSpectral
