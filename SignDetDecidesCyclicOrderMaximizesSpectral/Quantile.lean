/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import SignDetDecidesCyclicOrderMaximizesSpectral.Defs

/-!
# The quantile word

Let `μ` be a rational frequency vector on a finite set `K` of letters with all weights positive, `ks` a
ranking of `K` by `t/s`, and `L ≥ 1` an admissible length. There is a word `a_0, …, a_{L-1}` with
frequencies exactly `μ`, along which `t/s` is nondecreasing, such that for every real 2 by 2 matrix `M`
`L M(μ) = ∑_i h(a_i, a_{L-1-i})`. This is `exists_quantile_word`, the first claim of Lemma 7.6.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open MeasureTheory

section Setup

variable {K : Finset (ℕ × ℕ)} {μ : ℕ × ℕ → ℚ} {ks : List (ℕ × ℕ)} {L : ℕ}

/-- `m_j`, the number of letters of the word that belong to the first `j` letters of the ranking. -/
def cum (N : ℕ × ℕ → ℕ) (ks : List (ℕ × ℕ)) (j : ℕ) : ℕ := ((ks.take j).map N).sum

theorem cum_mono (N : ℕ × ℕ → ℕ) (ks : List (ℕ × ℕ)) : Monotone (cum N ks) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold cum
  rw [List.take_add_one, List.map_append, List.sum_append]
  omega

theorem cum_succ (N : ℕ × ℕ → ℕ) (ks : List (ℕ × ℕ)) {j : ℕ} (hj : j < ks.length) :
    cum N ks (j + 1) = cum N ks j + N ks[j] := by
  unfold cum
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj]
  simp

/-- The index in the ranking of the letter at position `i`. -/
noncomputable def idx (N : ℕ × ℕ → ℕ) (ks : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  sInf {j | i + 1 ≤ cum N ks (j + 1)}

variable {N : ℕ × ℕ → ℕ}

theorem idx_spec (hlen : cum N ks ks.length = L) {i : ℕ} (hi : i < L) :
    idx N ks i < ks.length ∧ cum N ks (idx N ks i) ≤ i ∧ i < cum N ks (idx N ks i + 1) := by
  have hpos : 0 < ks.length := by
    by_contra h
    have : ks.length = 0 := by omega
    rw [this] at hlen
    simp [cum] at hlen
    omega
  have hne : (ks.length - 1) ∈ {j | i + 1 ≤ cum N ks (j + 1)} := by
    show i + 1 ≤ cum N ks (ks.length - 1 + 1)
    rw [Nat.sub_add_cancel hpos, hlen]; omega
  have h1 : i + 1 ≤ cum N ks (idx N ks i + 1) := Nat.sInf_mem ⟨_, hne⟩
  have h2 : idx N ks i ≤ ks.length - 1 := Nat.sInf_le hne
  refine ⟨by omega, ?_, h1⟩
  rcases Nat.eq_zero_or_pos (idx N ks i) with h | h
  · rw [h]; simp [cum]
  · by_contra hc
    have : idx N ks i - 1 ∈ {j | i + 1 ≤ cum N ks (j + 1)} := by
      show i + 1 ≤ cum N ks (idx N ks i - 1 + 1)
      rw [Nat.sub_add_cancel h]; omega
    have := Nat.sInf_le this
    unfold idx at h this
    omega

theorem idx_eq_iff (hlen : cum N ks ks.length = L) {i j : ℕ} (hi : i < L) :
    idx N ks i = j ↔ cum N ks j ≤ i ∧ i < cum N ks (j + 1) := by
  obtain ⟨-, h1, h2⟩ := idx_spec hlen hi
  constructor
  · rintro rfl; exact ⟨h1, h2⟩
  · rintro ⟨h3, h4⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := cum_mono N ks (show idx N ks i + 1 ≤ j from h); omega
    · have := cum_mono N ks (show j + 1 ≤ idx N ks i from h); omega

theorem idx_mono (hlen : cum N ks ks.length = L) {i i' : ℕ} (hi : i' < L) (h : i ≤ i') :
    idx N ks i ≤ idx N ks i' := by
  obtain ⟨-, -, h2⟩ := idx_spec hlen hi
  exact Nat.sInf_le (show i + 1 ≤ cum N ks (idx N ks i' + 1) by omega)

end Setup

/-- Lemma 7.6, first claim. -/
theorem exists_quantile_word {K : Finset (ℕ × ℕ)} {μ : ℕ × ℕ → ℚ} (hμ : IsFrequencyVector K μ)
    {ks : List (ℕ × ℕ)} (hks : IsRanking K ks) {L : ℕ} (hL : 0 < L) (hadm : IsAdmissible K μ L) :
    ∃ a : Fin L → ℕ × ℕ, HasFrequencies K μ a ∧ (Monotone fun i => ratio (a i)) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        L * upperRate M μ ks = ∑ i, pairRate M (a i) (a (Fin.rev i)) := by
  classical
  obtain ⟨hnd, hK, hsort⟩ := hks
  choose! N hN using hadm
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hmem : ∀ k ∈ ks, k ∈ K := fun k hk => by rw [← hK]; exact List.mem_toFinset.2 hk
  have hcum : ∀ j, (L : ℝ) * ((ks.take j).map fun k => (μ k : ℝ)).sum = cum N ks j := by
    intro j
    have : ∀ l : List (ℕ × ℕ), (∀ k ∈ l, k ∈ K) →
        (L : ℝ) * (l.map fun k => (μ k : ℝ)).sum = ((l.map N).sum : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih =>
        intro h
        have h1 : (L : ℝ) * (μ k : ℝ) = N k := by exact_mod_cast hN k (h k (by simp))
        rw [List.map_cons, List.sum_cons, mul_add, ih fun x hx => h x (by simp [hx]), h1,
          List.map_cons, List.sum_cons]
        push_cast; ring
    exact this _ fun k hk => hmem k (List.mem_of_mem_take hk)
  have hlen : cum N ks ks.length = L := by
    have h1 := hcum ks.length
    rw [List.take_length] at h1
    have h2 : (ks.map fun k => (μ k : ℝ)).sum = 1 := by
      rw [← List.sum_toFinset _ hnd, hK]
      exact_mod_cast hμ.2
    rw [h2, mul_one] at h1
    exact_mod_cast h1.symm
  -- the quantile function is constant on each cell `(i / L, (i + 1) / L]` for `0 ≤ i < L`
  have hq : ∀ i < L, ∀ u : ℝ, (i : ℝ) / L < u → u ≤ ((i : ℝ) + 1) / L →
      quantile μ ks u = ks.getD (idx N ks i) (0, 0) := by
    intro i hi u h1 h2
    unfold quantile idx
    congr 2
    ext j
    simp only [Set.mem_ofPred_eq]
    rw [← mul_le_mul_iff_right₀ hLr, hcum]
    rw [div_lt_iff₀ hLr] at h1
    rw [le_div_iff₀ hLr] at h2
    constructor
    · intro h
      have : (i : ℝ) < cum N ks (j + 1) := by linarith
      exact_mod_cast this
    · intro h
      have : (i : ℝ) + 1 ≤ cum N ks (j + 1) := by exact_mod_cast h
      linarith
  let a : Fin L → ℕ × ℕ := fun i => ks.getD (idx N ks i) (0, 0)
  have ha : ∀ i : Fin L, ∃ h : idx N ks i < ks.length, a i = ks[idx N ks i] := fun i =>
    ⟨(idx_spec hlen i.isLt).1, by
      simp [a, List.getD_eq_getElem?_getD, (idx_spec hlen i.isLt).1]⟩
  refine ⟨a, ⟨fun i => ?_, fun k hk => ?_⟩, ?_, fun M => ?_⟩
  · obtain ⟨h, he⟩ := ha i
    rw [he]; exact hmem _ (List.getElem_mem h)
  · have hk' : k ∈ ks := by rw [← hK] at hk; exact List.mem_toFinset.1 hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
    rw [hN _ hk]
    have h1 : (Finset.univ.filter fun i => a i = ks[j]).card =
        ((Finset.range L).filter fun i => cum N ks j ≤ i ∧ i < cum N ks (j + 1)).card := by
      rw [← Finset.card_map Fin.valEmbedding]
      congr 1
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨i, h, rfl⟩
        obtain ⟨h2, he⟩ := ha i
        rw [he] at h
        exact ⟨i.isLt, (idx_eq_iff hlen i.isLt).1 ((hnd.getElem_inj_iff).1 h)⟩
      · rintro ⟨hi, h⟩
        refine ⟨⟨i, hi⟩, ?_, rfl⟩
        have h2 := (idx_eq_iff hlen hi).2 h
        obtain ⟨h3, he⟩ := ha ⟨i, hi⟩
        rw [he]
        simp only [h2]
    have h2 : (Finset.range L).filter (fun i => cum N ks j ≤ i ∧ i < cum N ks (j + 1)) =
        Finset.Ico (cum N ks j) (cum N ks (j + 1)) := by
      ext i
      have := cum_mono N ks (show j + 1 ≤ ks.length from hj)
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [h1, h2, Nat.card_Ico, cum_succ N ks hj, Nat.add_sub_cancel_left]
  · intro i i' hi
    obtain ⟨h, he⟩ := ha i
    obtain ⟨h', he'⟩ := ha i'
    simp only [he, he']
    rcases (idx_mono hlen i'.isLt hi).lt_or_eq with h1 | h1
    · exact List.pairwise_iff_getElem.1 hsort _ _ h h' h1
    · simp only [h1, le_refl]
  · let f : ℝ → ℝ := fun u => pairRate M (quantile μ ks u) (quantile μ ks (1 - u))
    let p : ℕ → ℝ := fun i => (i : ℝ) / L
    have hp : ∀ i, p i ≤ p (i + 1) := fun i => by
      simp only [p]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) hLr.le
    have hf : ∀ i : Fin L, Set.EqOn f (fun _ => pairRate M (a i) (a (Fin.rev i)))
        (Set.uIoo (p i) (p ((i : ℕ) + 1))) := by
      intro i u hu
      rw [Set.uIoo_of_le (hp i)] at hu
      obtain ⟨h1, h2⟩ := hu
      simp only [p] at h1 h2
      push_cast at h2
      simp only [f]
      rw [hq i i.isLt u h1 h2.le]
      have h3 : ((Fin.rev i : Fin L) : ℕ) = L - 1 - i := by rw [Fin.val_rev]; omega
      have h4 : ((L - 1 - (i : ℕ) : ℕ) : ℝ) = L - 1 - i := by
        have := i.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hq (L - 1 - i) (by omega) (1 - u) (by
        rw [h4, div_lt_iff₀ hLr]; rw [lt_div_iff₀ hLr] at h2; linarith) (by
        rw [h4, le_div_iff₀ hLr]; rw [div_lt_iff₀ hLr] at h1; linarith)]
      simp only [a, h3]
    have hint : ∀ i : Fin L, IntervalIntegrable f volume (p i) (p ((i : ℕ) + 1)) := fun i =>
      (intervalIntegrable_congr_uIoo (hf i)).2 intervalIntegrable_const
    have hval : ∀ i : Fin L, ∫ u in p i..p ((i : ℕ) + 1), f u =
        1 / L * pairRate M (a i) (a (Fin.rev i)) := by
      intro i
      rw [intervalIntegral.integral_congr_uIoo (hf i), intervalIntegral.integral_const, smul_eq_mul]
      simp only [p]
      push_cast
      ring
    have h0 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := p) (n := L)
      fun k hk => hint ⟨k, hk⟩
    have hp0 : p 0 = 0 := by simp [p]
    have hpL : p L = 1 := by simp only [p]; exact div_self hLr.ne'
    rw [hp0, hpL, Finset.sum_range, Finset.sum_congr rfl fun i _ => hval i, ← Finset.mul_sum] at h0
    rw [upperRate, ← h0, ← mul_assoc, mul_one_div_cancel hLr.ne', one_mul]

end SignDetDecidesCyclicOrderMaximizesSpectral
