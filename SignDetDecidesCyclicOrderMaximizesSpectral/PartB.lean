/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.Laps
public import SignDetDecidesCyclicOrderMaximizesSpectral.PartA

/-!
# Part B: the criterion, and one ordering that decides

For a family (B1) or (B2) with the hypotheses `IsValid` and a word of `L ≥ 1` letters, with product `P`,
total number `S` of halvings and `Q = 2^S P`, the file proves that `ρ(P) < 1` holds if and only if both
`tr Q < 2^S + (det M)^L` and `|det M|^L < 2^S`. For `L ≥ 3` letters numbered with `t/s` nondecreasing it
derives from Part A that every ordering is realizable if and only if the ordering along `C-`
(`det M < 0`) or along `C+` (`det M > 0`) is.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

/-- The second claim of Theorem B for one nonnegative matrix. -/
theorem specRadius_lt_one_iff {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : ∀ a b, 0 ≤ X a b) :
    specRadius X < 1 ↔ X.trace < 1 + X.det ∧ |X.det| < 1 := by
  have hr := specRadius_root X hX
  have ht := trace_le_two_mul X hX
  have h0 := trace_nonneg' X hX
  have hn := specRadius_nonneg X hX
  set r := specRadius X
  set T := X.trace
  set D := X.det
  have hD : D = r * (T - r) := by linear_combination hr
  have hf : 1 - T + D = (1 - r) * (1 - (T - r)) := by rw [hD]; ring
  constructor
  · intro h
    have h1 : 0 < (1 - r) * (1 - (T - r)) := mul_pos (by linarith) (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [abs_lt, hD]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    by_contra hc
    push Not at hc
    have h3 : 0 < (1 - r) * (1 - (T - r)) := by linarith
    have h4 : 1 < r := lt_of_le_of_ne hc (by rintro h; rw [← h] at h3; simp at h3)
    have h5 : 1 < T - r := by
      by_contra h6
      nlinarith
    have h6 := (abs_lt.1 h2).2
    rw [hD] at h6
    nlinarith

theorem wordMatrix_det (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) :
    2 ^ totalHalvings w * (wordMatrix M w).det = M.det ^ L := by
  have h1 : (wordMatrix M w).det = ∏ i, (letterMatrix (w i) * M).det := by
    rw [wordMatrix, ← Matrix.coe_detMonoidHom, map_list_prod, List.map_reverse,
      (List.reverse_perm _).prod_eq, List.map_ofFn, List.prod_ofFn]
    rfl
  have h2 : ∀ l : ℕ × ℕ, 2 ^ (l.1 + l.2) * (letterMatrix l * M).det = M.det := by
    intro l
    have : (letterMatrix l).det = (1 / 2) ^ l.1 * (1 / 2) ^ l.2 := by
      simp [letterMatrix, diagMat, Matrix.det_fin_two]
    rw [Matrix.det_mul, this, ← mul_assoc, ← pow_add, ← mul_pow]
    norm_num
  rw [h1, totalHalvings, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun i _ => h2 (w i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem second_claim {F : HalvingFamily} (hF : F.IsValid) {L : ℕ} [NeZero L] (w : Fin L → ℕ × ℕ) :
    specRadius (wordMatrix F.matrix w) < 1 ↔
      ((2 : ℝ) ^ totalHalvings w • wordMatrix F.matrix w).trace <
          2 ^ totalHalvings w + F.matrix.det ^ L ∧
        |F.matrix.det| ^ L < 2 ^ totalHalvings w := by
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  rw [specRadius_lt_one_iff (wordMatrix_ty hM w).nonneg, ← abs_pow, ← wordMatrix_det F.matrix w,
    Matrix.trace_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ totalHalvings w)]
  have h2 : (0 : ℝ) < 2 ^ totalHalvings w := by positivity
  constructor
  · rintro ⟨h, h'⟩; constructor <;> nlinarith
  · rintro ⟨h, h'⟩
    exact ⟨lt_of_mul_lt_mul_left (by linarith) h2.le, lt_of_mul_lt_mul_left (by linarith) h2.le⟩

theorem HalvingFamily.IsValid.det_ne_zero {F : HalvingFamily} (hF : F.IsValid) :
    F.matrix.det ≠ 0 := by
  cases F with
  | coupled a b e d c₀ f₀ =>
    obtain ⟨-, -, -, h, -⟩ := hF
    have h1 : (HalvingFamily.coupled a b e d c₀ f₀).matrix.det = ((a * d - b * e : ℤ) : ℝ) := by
      simp [HalvingFamily.matrix, Matrix.det_fin_two]
    rw [h1, Int.cast_ne_zero]
    intro h0
    rw [h0] at h
    simp at h
  | recurrence a b =>
    obtain ⟨-, h, -⟩ := hF
    simp [HalvingFamily.matrix, Matrix.det_fin_two]
    omega

/-! ### Words as cyclic products -/

theorem wordMatrix_eq_rev (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) :
    wordMatrix M w = (List.ofFn fun i => letterMatrix (w (Fin.rev i)) * M).prod := by
  rw [wordMatrix]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_reverse, List.length_ofFn] at h1
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 3
    apply Fin.ext
    simp only [Fin.val_rev]; omega

/-- Reading a word in time order from right to left reverses the arrangement. -/
theorem wordMatrix_comp (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (l : Fin L → ℕ × ℕ)
    (σ : Equiv.Perm (Fin L)) :
    wordMatrix M (l ∘ σ) = cyclicProduct M (fun i => (1 / 2) ^ (l i).1) (fun i => (1 / 2) ^ (l i).2)
      (Fin.revPerm.trans σ) := by
  rw [wordMatrix_eq_rev]; rfl

theorem neighbours_rev {L : ℕ} [NeZero L] (g : Equiv.Perm (Fin L)) (i j : Fin L) :
    Neighbours (Fin.revPerm.trans g) i j ↔ Neighbours g i j := by
  have key : ∀ (g g' : Equiv.Perm (Fin L)), (∀ k, g' k = g (Fin.rev k)) →
      Neighbours g' i j → Neighbours g i j := by
    rintro g g' h ⟨k, hk⟩
    refine ⟨Fin.rev (k + 1), ?_⟩
    have h1 : Fin.rev (k + 1) + 1 = Fin.rev k := by
      apply Fin.ext
      have := k.isLt
      rw [val_add_one, Fin.val_rev, Fin.val_rev, val_add_one]
      split_ifs <;> omega
    rw [h1, ← h, ← h]
    tauto
  exact ⟨key g _ fun k => rfl, key _ g fun k => by simp⟩

theorem one_ordering {F : HalvingFamily} (hF : F.IsValid) {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (l : Fin L → ℕ × ℕ) (hl : ∀ i, F.IsLetter (l i)) (hrank : Monotone fun i => ratio (l i)) :
    F.matrix.det ≠ 0 ∧
    (F.matrix.det < 0 → ∀ g : Equiv.Perm (Fin L), IsCMinus g →
      ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) ∧
    (0 < F.matrix.det → ∀ g : Equiv.Perm (Fin L), IsCPlus g →
      ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) := by
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  have hs : ∀ i, (0 : ℝ) < (1 / 2) ^ (l i).1 := fun i => by positivity
  have ht : ∀ i, (0 : ℝ) < (1 / 2) ^ (l i).2 := fun i => by positivity
  refine ⟨hF.det_ne_zero, fun hd g hg => ⟨fun h => h g, fun h σ => ?_⟩,
    fun hd g hg => ⟨fun h => h g, fun h σ => ?_⟩⟩
  · rw [realizable_iff hF (l ∘ _) fun i => hl _] at h ⊢
    refine lt_of_le_of_lt ?_ h
    rw [wordMatrix_comp, wordMatrix_comp]
    exact (max_det_neg F.matrix hM.nonneg L hL _ _ hs ht hrank hd (Fin.revPerm.trans g)
      (fun i j hij => by rw [neighbours_rev, hg i j hij]) _).2
  · rw [realizable_iff hF (l ∘ _) fun i => hl _] at h ⊢
    refine lt_of_le_of_lt ?_ h
    rw [wordMatrix_comp, wordMatrix_comp]
    exact (max_det_pos F.matrix hM.nonneg L hL _ _ hs ht hrank hd (Fin.revPerm.trans g)
      (fun i j hij => by rw [neighbours_rev, hg i j hij]) _).2

end SignDetDecidesCyclicOrderMaximizesSpectral
