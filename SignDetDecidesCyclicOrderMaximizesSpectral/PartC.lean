/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.Blocks
public import SignDetDecidesCyclicOrderMaximizesSpectral.Quantile

/-!
# Part C: long words with prescribed letter frequencies

`K` is a finite set of letters of a family (B1) or (B2) with the hypotheses `IsValid`, `μ` a rational
frequency vector on `K` with all weights positive, `ks` a ranking of `K` by `t/s`. With
`Z(w) = ln ρ(P(w)) = L rate(w) ln 2` for a word `w` of length `L ≥ 1`, the file proves the two-sided bound for
`det M < 0` and the upper bound for `det M > 0`, and the existence, for every admissible length `L ≥ 1`,
of words that come within a constant, which does not depend on `L`, of every value the bounds allow
(`det M < 0`) or of the upper bound (`det M > 0`). The statements of Part C follow.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix Filter Topology

/-- `Z(w) = ln ρ(P(w))`. -/
noncomputable def logRad (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) : ℝ :=
  Real.log (specRadius (wordMatrix M w))

/-- `ln ρ(D_k M)`. -/
noncomputable def logLetter (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ × ℕ) : ℝ :=
  Real.log (specRadius (letterMatrix k * M))

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem logRad_eq (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} [NeZero L] (w : Fin L → ℕ × ℕ) :
    logRad M w = L * Real.log 2 * wordRate M w := by
  have h1 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h2 := log_two_pos.ne'
  rw [logRad, wordRate, Real.logb]
  field_simp

section Freq

variable {K : Finset (ℕ × ℕ)} {μ : ℕ × ℕ → ℚ} {L : ℕ}

theorem HasFrequencies.sum {w : Fin L → ℕ × ℕ} (h : HasFrequencies K μ w) (f : ℕ × ℕ → ℝ) :
    ∑ i, f (w i) = L * ∑ k ∈ K, (μ k : ℝ) * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := K) (g := w) fun i _ => h.1 i,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul]
  have : (((Finset.univ.filter fun i => w i = k).card : ℕ) : ℝ) = L * μ k := by exact_mod_cast h.2 k hk
  rw [this]; ring

theorem HasFrequencies.comp {w : Fin L → ℕ × ℕ} (h : HasFrequencies K μ w) (σ : Equiv.Perm (Fin L)) :
    HasFrequencies K μ (w ∘ σ) := by
  refine ⟨fun i => h.1 _, fun k hk => ?_⟩
  rw [← h.2 k hk]
  congr 1
  refine Finset.card_equiv σ fun i => ?_
  simp

theorem HasFrequencies.exists_perm {w w' : Fin L → ℕ × ℕ} (h : HasFrequencies K μ w)
    (h' : HasFrequencies K μ w') : ∃ σ : Equiv.Perm (Fin L), w' = w ∘ σ := by
  apply exists_perm_of_card
  intro a
  by_cases ha : a ∈ K
  · have h1 := h.2 a ha
    rw [← h'.2 a ha] at h1
    exact_mod_cast h1.symm
  · have e : ∀ v : Fin L → ℕ × ℕ, (∀ i, v i ∈ K) → (Finset.univ.filter fun i => v i = a) = ∅ :=
      fun v hv => Finset.filter_eq_empty_iff.2 fun i _ hi => ha (hi ▸ hv i)
    rw [e _ h'.1, e _ h.1]

theorem HasFrequencies.sum_letter {w : Fin L → ℕ × ℕ} (h : HasFrequencies K μ w)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ i, logLetter M (w i) = L * Real.log 2 * meanRate M K μ := by
  rw [h.sum fun k => logLetter M k, meanRate, mul_assoc, Finset.mul_sum (a := Real.log 2)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [letterRate, Real.logb, logLetter]
  have h2 := log_two_pos.ne'
  field_simp

/-- Used to pass from given words to admissible lengths. -/
theorem HasFrequencies.admissible {w : Fin L → ℕ × ℕ} (h : HasFrequencies K μ w) :
    IsAdmissible K μ L := fun k hk => ⟨_, (h.2 k hk).symm⟩

end Freq

theorem wordMatrix_eq_cyclic (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) :
    wordMatrix M w = cyclicProduct M (fun i => (1 / 2) ^ (w i).1) (fun i => (1 / 2) ^ (w i).2)
      Fin.revPerm := wordMatrix_comp M w 1

/-! ### Bounds -/

section Bounds

variable {i₀ : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i₀ M) {K : Finset (ℕ × ℕ)}
  {μ : ℕ × ℕ → ℚ} {L : ℕ} [NeZero L] {w : Fin L → ℕ × ℕ} (hw : HasFrequencies K μ w)

include hM hw

theorem lower_of_det_neg (hdet : M.det < 0) :
    L * Real.log 2 * meanRate M K μ ≤ logRad M w ∧
      (L * Real.log 2 * meanRate M K μ < logRad M w ↔ ∃ i j, ratio (w i) ≠ ratio (w j)) := by
  have h := log_cyclic_of_det_neg hM (s := fun i => (1 / 2) ^ (w i).1)
    (t := fun i => (1 / 2) ^ (w i).2) (fun i => by positivity) (fun i => by positivity)
    Fin.revPerm hdet
  rw [← wordMatrix_eq_cyclic] at h
  rw [← hw.sum_letter M]
  exact h

theorem upper_of_det_pos (hdet : 0 < M.det) :
    logRad M w ≤ L * Real.log 2 * meanRate M K μ ∧
      (logRad M w < L * Real.log 2 * meanRate M K μ ↔ ∃ i j, ratio (w i) ≠ ratio (w j)) := by
  have h := log_cyclic_of_det_pos hM (s := fun i => (1 / 2) ^ (w i).1)
    (t := fun i => (1 / 2) ^ (w i).2) (fun i => by positivity) (fun i => by positivity)
    Fin.revPerm hdet
  rw [← wordMatrix_eq_cyclic] at h
  rw [← hw.sum_letter M]
  exact h

omit hM hw [NeZero L] in
theorem sum_pairRate (a : Fin L → ℕ × ℕ) : ∑ i, 1 / 2 * Real.log (specRadius
      (letterMatrix (a i) * M * letterMatrix (a (Fin.rev i)) * M)) =
    Real.log 2 * ∑ i, pairRate M (a i) (a (Fin.rev i)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairRate, Real.logb]
  have h2 := log_two_pos.ne'
  field_simp

/-- Section 7.3 for words. -/
theorem upper_of_det_neg (hdet : M.det < 0) (hμ : IsFrequencyVector K μ) {ks : List (ℕ × ℕ)}
    (hks : IsRanking K ks) : logRad M w ≤ L * Real.log 2 * upperRate M μ ks := by
  obtain ⟨a, ha, hmono, hsum⟩ := exists_quantile_word hμ hks (NeZero.pos L) hw.admissible
  obtain ⟨σ, rfl⟩ := ha.exists_perm hw
  have h := log_cyclic_le_opposite hM hdet (s := fun i => (1 / 2) ^ (a i).1)
    (t := fun i => (1 / 2) ^ (a i).2) (fun i => by positivity) (fun i => by positivity) hmono
    (Fin.revPerm.trans σ)
  rw [← wordMatrix_comp] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_comm (L : ℝ), mul_assoc, hsum M, ← sum_pairRate]
  rfl

end Bounds

/-! ### Words close to the bounds -/

theorem zipWith_reverse_sum (H : ℕ × ℕ → ℕ × ℕ → ℝ) {L : ℕ} (a : Fin L → ℕ × ℕ) :
    (List.zipWith H (List.ofFn a) (List.ofFn a).reverse).sum = ∑ i, H (a i) (a (Fin.rev i)) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h2
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]; omega

theorem specRadius_mul_comm {i₀ : Fin 2} {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i₀ X)
    (hY : Ty i₀ Y) : specRadius (X * Y) = specRadius (Y * X) :=
  specRadius_congr _ _ (hX.mul hY).nonneg (hY.mul hX).nonneg
    (by rw [Matrix.det_mul, Matrix.det_mul, mul_comm]) (Matrix.trace_mul_comm X Y)

theorem specRadius_mul_self {i₀ : Fin 2} {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i₀ X) :
    specRadius (X * X) = specRadius X * specRadius X := by
  obtain ⟨u, hu, h⟩ := exists_right X hX.nonneg hX.off01 hX.off10
  refine specRadius_eq_of_eigen _ (hX.mul hX).nonneg u hu _ ?_
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]

section Words

variable {i₀ : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i₀ M) (K : Finset (ℕ × ℕ))

include hM

/-- Takes the place of the block word (7.4): one ordering of each word, with a constant that serves all
lengths. -/
theorem exists_low_word : ∃ C, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (a : Fin L → ℕ × ℕ), (∀ i, a i ∈ K) →
    ∃ σ : Equiv.Perm (Fin L), |logRad M (a ∘ σ) - ∑ i, logLetter M (a i)| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_grouped (fun k => letterMatrix k * M) (letterMatrix_mul_ty hM) K.toList
  refine ⟨C, hC, fun L _ a ha => ?_⟩
  obtain ⟨l', hp, hn⟩ := h (List.ofFn a) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Finset.mem_toList.2 (ha i))
  obtain ⟨σ, hσ⟩ := exists_perm_of_list a l' hp
  refine ⟨σ, ?_⟩
  rw [← hσ, ← wordMatrix_eq_map, List.map_ofFn, List.sum_ofFn] at hn
  exact hn.log (wordMatrix_ty hM _)

/-- Takes the place of the pair word (7.5): one ordering of each word, with a constant that serves all
lengths. -/
theorem exists_high_word : ∃ C, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (a : Fin L → ℕ × ℕ), (∀ i, a i ∈ K) →
    ∃ σ : Equiv.Perm (Fin L), |logRad M (a ∘ σ) - ∑ i, 1 / 2 * Real.log (specRadius
      (letterMatrix (a i) * M * letterMatrix (a (Fin.rev i)) * M))| ≤ C := by
  let Φ : ℕ × ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k => letterMatrix k * M
  have hΦ : ∀ k, Ty i₀ (Φ k) := letterMatrix_mul_ty hM
  let Ψ : (ℕ × ℕ) × (ℕ × ℕ) → Matrix (Fin 2) (Fin 2) ℝ := fun p => Φ p.2 * Φ p.1
  obtain ⟨C, hC, h⟩ := exists_grouped Φ hΦ K.toList
  obtain ⟨D, hD, h'⟩ := exists_grouped Ψ (fun p => (hΦ _).mul (hΦ _)) (K ×ˢ K).toList
  refine ⟨C + D, add_nonneg hC hD, fun L _ a ha => ?_⟩
  obtain ⟨pr, rest, -, hperm, hsum⟩ := exists_pairs (List.ofFn a)
  have hmem : ∀ x ∈ (pr.flatMap fun p => [p.1, p.2]) ++ rest, x ∈ K := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hperm.mem_iff.1 hx)
    exact ha i
  obtain ⟨rest', hp1, hn1⟩ := h rest fun x hx =>
    Finset.mem_toList.2 (hmem x (List.mem_append_right _ hx))
  obtain ⟨pr', hp2, hn2⟩ := h' pr fun p hp => Finset.mem_toList.2 (Finset.mem_product.2
    ⟨hmem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)),
      hmem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩)
  obtain ⟨σ, hσ⟩ := exists_perm_of_list a ((pr'.flatMap fun p => [p.1, p.2]) ++ rest')
    (((hp2.flatMap_right _).append hp1).trans hperm)
  refine ⟨σ, ?_⟩
  have hflat : ∀ q : List ((ℕ × ℕ) × (ℕ × ℕ)),
      ((q.flatMap fun p => [p.1, p.2]).map Φ).reverse.prod = (q.map Ψ).reverse.prod := by
    intro q
    induction q with
    | nil => simp
    | cons p q ih =>
      rw [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append, ih, List.map_cons,
        List.reverse_cons, List.prod_append]
      simp [Ψ]
  have hmat : wordMatrix M (a ∘ σ) = (rest'.map Φ).reverse.prod * (pr'.map Ψ).reverse.prod := by
    rw [wordMatrix_eq_map, hσ, List.map_append, List.reverse_append, List.prod_append, hflat]
  have hn := hn1.mul hn2
  rw [← hmat] at hn
  have h1 := hn.log (wordMatrix_ty hM _)
  let H : ℕ × ℕ → ℕ × ℕ → ℝ := fun k l => 1 / 2 * Real.log (specRadius (Φ k * Φ l))
  have h2 := hsum H fun x y => by simp only [H]; rw [specRadius_mul_comm (hΦ x) (hΦ y)]
  rw [zipWith_reverse_sum] at h2
  have e1 : ∑ i, 1 / 2 * Real.log (specRadius
      (letterMatrix (a i) * M * letterMatrix (a (Fin.rev i)) * M)) = ∑ i, H (a i) (a (Fin.rev i)) := by
    simp only [H, Φ, mul_assoc]
  have e2 : (rest.map fun x => H x x) = rest.map fun x => Real.log (specRadius (Φ x)) := by
    refine List.map_congr_left fun x _ => ?_
    have := (hΦ x).specRadius_pos.ne'
    simp only [H]
    rw [specRadius_mul_self (hΦ x), Real.log_mul this this]; ring
  have e3 : 2 * (pr.map fun p => H p.1 p.2).sum =
      (pr.map fun p => Real.log (specRadius (Ψ p))).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [H, Ψ]
    rw [specRadius_mul_comm (hΦ p.1) (hΦ p.2)]; ring
  rw [e1, h2, e2, e3, add_comm]
  exact h1

/-- Section 7.4: for every admissible length, every value from `L ln 2 m(μ)` to `L ln 2 M(μ)` is attained
up to a constant that does not depend on the length. -/
theorem exists_word_between {μ : ℕ × ℕ → ℚ} (hμ : IsFrequencyVector K μ)
    {ks : List (ℕ × ℕ)} (hks : IsRanking K ks) : ∃ C, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L],
      IsAdmissible K μ L → ∀ x ∈ Set.Icc (meanRate M K μ) (upperRate M μ ks),
        ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ |logRad M w - L * Real.log 2 * x| ≤ C := by
  obtain ⟨C₁, h1, low⟩ := exists_low_word hM K
  obtain ⟨C₂, h2, high⟩ := exists_high_word hM K
  obtain ⟨C₃, h3, swp⟩ := exists_swap_bound hM K
  refine ⟨C₁ + C₂ + C₃, by positivity, fun L _ hadm x hx => ?_⟩
  obtain ⟨a, ha, -, hsum⟩ := exists_quantile_word hμ hks (NeZero.pos L) hadm
  obtain ⟨σ, hσ⟩ := low L a ha.1
  obtain ⟨τ, hτ⟩ := high L a ha.1
  rw [ha.sum_letter M] at hσ
  rw [sum_pairRate a, ← hsum M, ← mul_assoc, mul_comm (Real.log 2)] at hτ
  have hL : (0 : ℝ) < L * Real.log 2 :=
    mul_pos (by exact_mod_cast NeZero.pos L) log_two_pos
  have x1 := mul_le_mul_of_nonneg_left hx.1 hL.le
  have x2 := mul_le_mul_of_nonneg_left hx.2 hL.le
  rw [abs_le] at hσ hτ
  rcases le_total (L * Real.log 2 * x) (logRad M (a ∘ σ)) with h | h
  · refine ⟨a ∘ σ, ha.comp σ, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · rcases le_total (logRad M (a ∘ τ)) (L * Real.log 2 * x) with h' | h'
    · refine ⟨a ∘ τ, ha.comp τ, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨π, hπ⟩ := (ha.comp σ).exists_perm (ha.comp τ)
      rw [hπ] at h'
      obtain ⟨ν, hν⟩ := exists_between (K := K) (logRad M) h3 (fun w hw i j => swp L w hw i j) π (a ∘ σ)
        (ha.comp σ).1 _ h h'
      exact ⟨(a ∘ σ) ∘ ν, (ha.comp σ).comp ν, hν.trans (by linarith)⟩

/-- Section 7.4 for `det M > 0`. -/
theorem exists_word_of_mean {μ : ℕ × ℕ → ℚ} (hμ : IsFrequencyVector K μ) :
    ∃ C, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], IsAdmissible K μ L →
        ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧
          |logRad M w - L * Real.log 2 * meanRate M K μ| ≤ C := by
  obtain ⟨C₁, h1, low⟩ := exists_low_word hM K
  refine ⟨C₁, h1, fun L _ hadm => ?_⟩
  obtain ⟨ks, hks⟩ : ∃ ks, IsRanking K ks := by
    refine ⟨K.toList.mergeSort fun k l => decide (ratio k ≤ ratio l), ?_, ?_, ?_⟩
    · exact (List.mergeSort_perm _ _).nodup_iff.2 K.nodup_toList
    · ext k
      rw [List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    · have := List.pairwise_mergeSort (le := fun k l => decide (ratio k ≤ ratio l))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
        (fun a b => by simpa using le_total (ratio a) (ratio b)) K.toList
      exact this.imp fun h => by simpa using h
  obtain ⟨a, ha, -, -⟩ := exists_quantile_word hμ hks (NeZero.pos L) hadm
  obtain ⟨σ, hσ⟩ := low L a ha.1
  rw [ha.sum_letter M] at hσ
  exact ⟨a ∘ σ, ha.comp σ, hσ⟩

end Words

/-! ### Limits of rates -/

theorem admissible_mul {K : Finset (ℕ × ℕ)} {μ : ℕ × ℕ → ℚ} (hμ : IsFrequencyVector K μ) (m : ℕ) :
    IsAdmissible K μ (m * ∏ k ∈ K, (μ k).den) := by
  intro k hk
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun k => (μ k).den) hk
  refine ⟨m * d * (μ k).num.toNat, ?_⟩
  have h1 : ((μ k).num.toNat : ℚ) = (μ k).num := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 (hμ.1 k hk).le)
    exact_mod_cast this
  have h2 : (μ k) * (μ k).den = (μ k).num := Rat.mul_den_eq_num _
  rw [hd]
  push_cast
  rw [h1, ← h2]
  ring

theorem mem_rateLimits {M : Matrix (Fin 2) (Fin 2) ℝ} {K : Finset (ℕ × ℕ)} {μ : ℕ × ℕ → ℚ}
    (hμ : IsFrequencyVector K μ) {x C : ℝ} (h : ∀ (L : ℕ) [NeZero L], IsAdmissible K μ L →
      ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ |logRad M w - L * Real.log 2 * x| ≤ C) :
    x ∈ rateLimits M K μ := by
  set q := ∏ k ∈ K, (μ k).den
  have hq : 0 < q := Finset.prod_pos fun k _ => (μ k).den_pos
  have hpos : ∀ j : ℕ, 0 < (j + 1) * q := fun j => Nat.mul_pos (Nat.succ_pos j) hq
  choose w hw1 hw2 using fun j : ℕ =>
    have : NeZero ((j + 1) * q) := ⟨(hpos j).ne'⟩
    h ((j + 1) * q) (admissible_mul hμ (j + 1))
  have hlim : Tendsto (fun j : ℕ => (j + 1) * q) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (Nat.le_mul_of_pos_right _ hq)) tendsto_id
  refine ⟨fun j => (j + 1) * q, w, hw1, hlim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim' : Tendsto (fun j : ℕ => (((j + 1) * q : ℕ) : ℝ) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hlim).atTop_mul_const log_two_pos
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (hlim'.const_div_atTop C)
  have : NeZero ((j + 1) * q) := ⟨(hpos j).ne'⟩
  have hL : (0 : ℝ) < ((j + 1) * q : ℕ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hpos j) log_two_pos
  have h2 := hw2 j
  rw [logRad_eq, ← mul_sub, abs_mul, abs_of_pos hL] at h2
  rw [Real.norm_eq_abs, le_div_iff₀ hL, mul_comm]
  exact h2

/-! ### Realizability -/

section Realize

variable {F : HalvingFamily} (hF : F.IsValid) {L : ℕ} [NeZero L] {w : Fin L → ℕ × ℕ}
  (hw : ∀ i, F.IsLetter (w i))

include hF hw

/-- A word is realizable exactly when its rate is negative; it is never `0` (Lemma 6.3). -/
theorem realizable_iff_logRad : (F.Realizable w ↔ logRad F.matrix w < 0) ∧ logRad F.matrix w ≠ 0 := by
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  have hpos := (wordMatrix_ty hM w).specRadius_pos
  constructor
  · rw [realizable_iff hF w hw, logRad, Real.log_neg_iff hpos]
  · intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · linarith
    · exact specRadius_word_ne_one hF w hw h
    · linarith

end Realize

theorem partC_neg (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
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
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  have hpos : ∀ (L : ℕ) [NeZero L], (0 : ℝ) < L * Real.log 2 := fun L _ =>
    mul_pos (by exact_mod_cast NeZero.pos L) log_two_pos
  have bd : ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w →
      meanRate F.matrix K μ ≤ wordRate F.matrix w ∧
      wordRate F.matrix w ≤ upperRate F.matrix μ ks ∧
      (meanRate F.matrix K μ < wordRate F.matrix w ↔ ∃ i j, ratio (w i) ≠ ratio (w j)) := by
    intro L _ w hw
    have h1 := lower_of_det_neg hM hw hdet
    have h2 := upper_of_det_neg hM hw hdet hμ hks
    rw [logRad_eq] at h1 h2
    exact ⟨le_of_mul_le_mul_left h1.1 (hpos L), le_of_mul_le_mul_left h2 (hpos L),
      by rw [← h1.2, mul_lt_mul_iff_right₀ (hpos L)]⟩
  obtain ⟨C, hC, hex⟩ := exists_word_between hM K hμ hks
  have hle : meanRate F.matrix K μ ≤ upperRate F.matrix μ ks := by
    have hq : 0 < 1 * ∏ k ∈ K, (μ k).den := by
      rw [one_mul]; exact Finset.prod_pos fun k _ => (μ k).den_pos
    have : NeZero (1 * ∏ k ∈ K, (μ k).den) := ⟨hq.ne'⟩
    obtain ⟨a, ha, -⟩ := exists_quantile_word hμ hks hq (admissible_mul hμ 1)
    exact (bd _ a ha).1.trans (bd _ a ha).2.1
  refine ⟨bd, ?_, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨L, w, hw, hL, hx⟩
      have hev : ∀ᶠ j in atTop, wordRate F.matrix (w j) ∈
          Set.Icc (meanRate F.matrix K μ) (upperRate F.matrix μ ks) := by
        filter_upwards [hL.eventually_ge_atTop 1] with j hj
        have : NeZero (L j) := ⟨by omega⟩
        exact ⟨(bd _ _ (hw j)).1, (bd _ _ (hw j)).2.1⟩
      exact isClosed_Icc.mem_of_tendsto hx hev
    · intro x hx
      exact mem_rateLimits hμ fun L _ hL => hex L hL x hx
  · intro h L _ w hw hr
    have h1 := (realizable_iff_logRad hF fun i => hK _ (hw.1 i)).1.1 hr
    have h2 := (lower_of_det_neg hM hw hdet).1
    linarith [mul_nonneg (hpos L).le h]
  · intro h L _ w hw
    have h1 := realizable_iff_logRad hF fun i => hK _ (hw.1 i)
    have h2 := upper_of_det_neg hM hw hdet hμ hks
    exact h1.1.2 (lt_of_le_of_ne (h2.trans (mul_nonpos_of_nonneg_of_nonpos (hpos L).le h)) h1.2)
  · intro hm hu
    obtain ⟨L₁, hL₁⟩ := exists_nat_gt (C / (Real.log 2 * -meanRate F.matrix K μ))
    obtain ⟨L₂, hL₂⟩ := exists_nat_gt (C / (Real.log 2 * upperRate F.matrix μ ks))
    rw [div_lt_iff₀ (mul_pos log_two_pos (neg_pos.2 hm))] at hL₁
    rw [div_lt_iff₀ (mul_pos log_two_pos hu)] at hL₂
    refine ⟨max L₁ L₂, fun F' hF' he hK' L _ hL hadm => ⟨?_, ?_⟩⟩
    · obtain ⟨w, hw, h⟩ := hex L hadm _ (Set.left_mem_Icc.2 hle)
      refine ⟨w, hw, (realizable_iff_logRad hF' fun i => hK' _ (hw.1 i)).1.2 ?_⟩
      rw [he]
      have h1 : (L₁ : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos log_two_pos (neg_pos.2 hm)).le
      linarith [(abs_le.1 h).2]
    · obtain ⟨w, hw, h⟩ := hex L hadm _ (Set.right_mem_Icc.2 hle)
      refine ⟨w, hw, fun hr => ?_⟩
      have h0 := (realizable_iff_logRad hF' fun i => hK' _ (hw.1 i)).1.1 hr
      rw [he] at h0
      have h1 : (L₂ : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos log_two_pos hu).le
      linarith [(abs_le.1 h).1]

theorem partC_pos (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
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
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  have hpos : ∀ (L : ℕ) [NeZero L], (0 : ℝ) < L * Real.log 2 := fun L _ =>
    mul_pos (by exact_mod_cast NeZero.pos L) log_two_pos
  have bd : ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), HasFrequencies K μ w →
      wordRate F.matrix w ≤ meanRate F.matrix K μ ∧
      (wordRate F.matrix w < meanRate F.matrix K μ ↔ ∃ i j, ratio (w i) ≠ ratio (w j)) := by
    intro L _ w hw
    have h1 := upper_of_det_pos hM hw hdet
    rw [logRad_eq] at h1
    exact ⟨le_of_mul_le_mul_left h1.1 (hpos L), by rw [← h1.2, mul_lt_mul_iff_right₀ (hpos L)]⟩
  obtain ⟨C, hC, hex⟩ := exists_word_of_mean hM K hμ
  have hmem : meanRate F.matrix K μ ∈ rateLimits F.matrix K μ :=
    mem_rateLimits hμ fun L _ hL => hex L hL
  have hlarge : 0 < meanRate F.matrix K μ →
      ∃ L₀ : ℕ, ∀ F' : HalvingFamily, F'.IsValid → F'.matrix = F.matrix → (∀ k ∈ K, F'.IsLetter k) →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsAdmissible K μ L →
          ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w := by
    intro hm
    obtain ⟨L₁, hL₁⟩ := exists_nat_gt (C / (Real.log 2 * meanRate F.matrix K μ))
    rw [div_lt_iff₀ (mul_pos log_two_pos hm)] at hL₁
    refine ⟨L₁, fun F' hF' he hK' L _ hL hadm => ?_⟩
    obtain ⟨w, hw, h⟩ := hex L hadm
    refine ⟨w, hw, fun hr => ?_⟩
    have h0 := (realizable_iff_logRad hF' fun i => hK' _ (hw.1 i)).1.1 hr
    rw [he] at h0
    have h1 : (L₁ : ℝ) ≤ L := by exact_mod_cast hL
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos log_two_pos hm).le
    linarith [(abs_le.1 h).1]
  refine ⟨bd, ⟨?_, fun y hy => hy hmem⟩, hmem, ⟨?_, ?_⟩, hlarge⟩
  · rintro x ⟨L, w, hw, hL, hx⟩
    have hev : ∀ᶠ j in atTop, wordRate F.matrix (w j) ≤ meanRate F.matrix K μ := by
      filter_upwards [hL.eventually_ge_atTop 1] with j hj
      have : NeZero (L j) := ⟨by omega⟩
      exact (bd _ _ (hw j)).1
    exact le_of_tendsto hx hev
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨L₀, hL₀⟩ := hlarge hc
    have hq : 0 < ∏ k ∈ K, (μ k).den := Finset.prod_pos fun k _ => (μ k).den_pos
    have : NeZero ((L₀ + 1) * ∏ k ∈ K, (μ k).den) := ⟨(Nat.mul_pos (Nat.succ_pos _) hq).ne'⟩
    obtain ⟨w, hw, hr⟩ := hL₀ F hF rfl hK ((L₀ + 1) * ∏ k ∈ K, (μ k).den)
      ((Nat.le_succ L₀).trans (Nat.le_mul_of_pos_right _ hq)) (admissible_mul hμ _)
    exact hr (h _ w hw)
  · intro h L _ w hw
    have h1 := realizable_iff_logRad hF fun i => hK _ (hw.1 i)
    have h2 := (upper_of_det_pos hM hw hdet).1
    exact h1.1.2 (lt_of_le_of_ne (h2.trans (mul_nonpos_of_nonneg_of_nonpos (hpos L).le h)) h1.2)

end SignDetDecidesCyclicOrderMaximizesSpectral
