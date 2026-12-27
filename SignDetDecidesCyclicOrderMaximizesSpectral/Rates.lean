/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignDetDecidesCyclicOrderMaximizesSpectral.PartA

/-!
# Bounds for the logarithm of the spectral radius of a cyclic product

Let `M` be a nonnegative 2 by 2 matrix with positive off-diagonal entries and a positive diagonal entry,
let `n ≥ 1`, and let `D_i = diag(s_i, t_i)`, for `i` in `Fin n`, have positive entries. For every
arrangement `g` the file proves:

* `log_cyclic_of_det_neg`, `log_cyclic_of_det_pos`: the comparison of `ln ρ` of the cyclic product with
  `∑_i ln ρ(D_i M)`, with the case of equality;
* `log_cyclic_le_opposite`: if `det M < 0` and `t_i / s_i` is nondecreasing, then `ln ρ` of the cyclic
  product is at most `∑_i (1/2) ln ρ(D_i M D_{n-1-i} M)`, where the indices run from `0` to `n - 1`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix Filter Topology

/-! ### Opposite pairing -/

/-- Lemma 7.5, for a function `c` in place of the pair rates. -/
theorem sum_le_opposite {n : ℕ} (c : Fin n → Fin n → ℝ)
    (h : ∀ i i' j j', i ≤ i' → j ≤ j' → c i j + c i' j' ≤ c i j' + c i' j) (σ : Equiv.Perm (Fin n)) :
    ∑ i, c i (σ i) ≤ ∑ i, c i (Fin.rev i) := by
  induction hN : ∑ i : Fin n, (i : ℕ) * (σ i : ℕ) using Nat.strong_induction_on generalizing σ with
  | _ N ih =>
  by_cases hanti : ∀ i j, i < j → σ j < σ i
  · have h1 : StrictMono fun i => Fin.rev (σ i) := fun i j hij => Fin.rev_lt_rev.2 (hanti i j hij)
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    have h2 : Fin.rev (σ i) = i := le_antisymm h1.apply_le h1.le_apply
    rw [← Fin.rev_eq_iff.1 h2]
  · push Not at hanti
    obtain ⟨i, j, hij, hσ⟩ := hanti
    have hσ' : σ i < σ j := lt_of_le_of_ne hσ fun h => hij.ne (σ.injective h)
    have hdiff : ∀ (R : Type) [AddCommGroup R] (d : Fin n → Fin n → R),
        ∑ k, d k ((σ * Equiv.swap i j) k) - ∑ k, d k (σ k) =
          (d i (σ j) - d i (σ i)) + (d j (σ i) - d j (σ j)) := by
      intro R _ d
      rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {i, j})]
      · rw [Finset.sum_pair hij.ne]
        simp
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    have h1 := hdiff ℝ c
    have h2 := hdiff ℤ fun k l => ((k : ℕ) : ℤ) * ((l : ℕ) : ℤ)
    have hij' : ((i : ℕ) : ℤ) < (j : ℕ) := by exact_mod_cast hij
    have hs' : ((σ i : ℕ) : ℤ) < (σ j : ℕ) := by exact_mod_cast hσ'
    have hlt : ∑ k : Fin n, (k : ℕ) * ((σ * Equiv.swap i j) k : ℕ) < N := by
      rw [← hN]
      have h3 := mul_pos (sub_pos.2 hij') (sub_pos.2 hs')
      have h4 : ∑ k : Fin n, ((k : ℕ) : ℤ) * (((σ * Equiv.swap i j) k : ℕ) : ℤ) <
          ∑ k : Fin n, ((k : ℕ) : ℤ) * ((σ k : ℕ) : ℤ) := by linarith
      exact_mod_cast h4
    have h3 := ih _ hlt (σ * Equiv.swap i j) rfl
    have h4 := h i j (σ i) (σ j) hij.le hσ
    linarith

/-! ### Conjugation to a symmetric matrix -/

/-- Lemma 1.1, for a matrix with positive off-diagonal entries. -/
theorem exists_symmetric {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 ≤ M a b) (h01 : 0 < M 0 1)
    (h10 : 0 < M 1 0) : ∃ M' : Matrix (Fin 2) (Fin 2) ℝ, M' 1 0 = M' 0 1 ∧ M'.det = M.det ∧
      (∀ i, Ty i M → Ty i M') ∧ ((∀ a b, 0 < M a b) → ∀ a b, 0 < M' a b) ∧
      ∀ (n : ℕ) (s t : Fin n → ℝ), (∀ i, 0 < s i) → (∀ i, 0 < t i) → ∀ g : Equiv.Perm (Fin n),
        specRadius (cyclicProduct M' s t g) = specRadius (cyclicProduct M s t g) := by
  have hc : 0 < √(M 0 1 / M 1 0) := Real.sqrt_pos.2 (div_pos h01 h10)
  set c := √(M 0 1 / M 1 0) with hcdef
  have hcc : c * c = M 0 1 / M 1 0 := Real.mul_self_sqrt (div_pos h01 h10).le
  have e : diagMat 1 c * M * diagMat 1 (1 / c) = !![M 0 0, M 0 1 / c; c * M 1 0, M 1 1] := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, diagMat_mul_zero, diagMat_mul_one] <;>
      simp [diagMat] <;> field_simp
  have hdet : (diagMat 1 c * M * diagMat 1 (1 / c)).det = M.det := by
    rw [e, Matrix.det_fin_two_of, Matrix.det_fin_two]
    field_simp
  have hnn : ∀ a b, 0 ≤ (diagMat 1 c * M * diagMat 1 (1 / c)) a b := by
    rw [e]
    have := hM 0 0
    have := hM 1 1
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> positivity
  refine ⟨diagMat 1 c * M * diagMat 1 (1 / c), ?_, hdet, ?_, ?_, ?_⟩
  · rw [e]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    rw [eq_div_iff hc.ne']
    calc c * M 1 0 * c = c * c * M 1 0 := by ring
      _ = M 0 1 := by rw [hcc]; field_simp
  · intro i hi
    have hd := hi.diag
    refine ⟨hnn, ?_, ?_, ?_⟩
    · rw [e]; simp; positivity
    · rw [e]; simp; positivity
    · rw [e]; fin_cases i <;> simpa using hd
  · intro hpos
    rw [e]
    have := hpos 0 0
    have := hpos 1 1
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> positivity
  · intro n s t hs ht g
    apply specRadius_congr _ _ (cyclicProduct_nonneg s t hs ht hnn g)
      (cyclicProduct_nonneg s t hs ht hM g)
    · rw [cyclicProduct_det, cyclicProduct_det]
      simp only [Matrix.det_mul (diagMat _ _), hdet]
    · exact cyclicProduct_conj s t M hc.ne' g

theorem cyclicProduct_one (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    cyclicProduct M (fun _ : Fin 1 => s) (fun _ => t) 1 = diagMat s t * M := by
  simp [cyclicProduct]

theorem cyclicProduct_two (M : Matrix (Fin 2) (Fin 2) ℝ) (s t s' t' : ℝ) :
    cyclicProduct M ![s, s'] ![t, t'] 1 = diagMat s t * M * diagMat s' t' * M := by
  simp [cyclicProduct, List.ofFn_succ, mul_assoc]

theorem cyclicProduct_ty {i₀ : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i₀ M) {n : ℕ} [NeZero n]
    {s t : Fin n → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (g : Equiv.Perm (Fin n)) :
    Ty i₀ (cyclicProduct M s t g) := by
  rw [cyclicProduct_eq_seg]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have h := seg_ty (i := i₀) (fun k => diagMat (s (g (Fin.ofNat n k))) (t (g (Fin.ofNat n k))) * M)
    (m + 1) (fun k _ => hM.diagMat_mul (hs _) (ht _)) m 0 (by omega)
  rwa [← hm] at h

/-! ### Comparison with the one-letter rates -/

section OneLetter

variable {i₀ : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i₀ M) {n : ℕ} [NeZero n]
  {s t : Fin n → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (g : Equiv.Perm (Fin n))

include hM hs ht

omit hM hs ht in
theorem sum_range_eq (F : ℝ → ℝ → ℝ) : ∑ k ∈ Finset.range n,
    F (s (g (Fin.ofNat n k))) (t (g (Fin.ofNat n k))) = ∑ i, F (s i) (t i) := by
  rw [Finset.sum_range, ← Equiv.sum_comp g fun i => F (s i) (t i)]
  simp only [ofNat_val']

theorem log_cyclic_of_ratio_eq (h : ∀ i j, t i / s i = t j / s j) :
    Real.log (specRadius (cyclicProduct M s t g)) =
      ∑ i, Real.log (specRadius (diagMat (s i) (t i) * M)) := by
  rw [cyclicProduct_eq_seg, log_eq_sum_of_ratio_eq hM _ _ (fun k => hs _) (fun k => ht _) n
    (NeZero.pos n) fun k _ => h _ _]
  exact sum_range_eq g fun x y => Real.log (specRadius (diagMat x y * M))

omit hM hs ht in
theorem exists_ratio_ne (h : ∃ i j, t i / s i ≠ t j / s j) : ∃ j ≤ n, ∃ k ≤ n,
    t (g (Fin.ofNat n j)) / s (g (Fin.ofNat n j)) ≠
      t (g (Fin.ofNat n k)) / s (g (Fin.ofNat n k)) := by
  obtain ⟨i, j, h⟩ := h
  refine ⟨g.symm i, (g.symm i).isLt.le, g.symm j, (g.symm j).isLt.le, ?_⟩
  simpa only [ofNat_val', Equiv.apply_symm_apply] using h

/-- Section 7.2 for `det M < 0`, for the cyclic product. -/
theorem log_cyclic_of_det_neg (hdet : M.det < 0) :
    ∑ i, Real.log (specRadius (diagMat (s i) (t i) * M)) ≤
        Real.log (specRadius (cyclicProduct M s t g)) ∧
      (∑ i, Real.log (specRadius (diagMat (s i) (t i) * M)) <
        Real.log (specRadius (cyclicProduct M s t g)) ↔ ∃ i j, t i / s i ≠ t j / s j) := by
  obtain ⟨M', hsym, hd, hty, -, hρ⟩ := exists_symmetric hM.nonneg hM.off01 hM.off10
  have h1 : ∀ x y, 0 < x → 0 < y → specRadius (diagMat x y * M') = specRadius (diagMat x y * M) :=
    fun x y hx hy => by
      rw [← cyclicProduct_one, hρ 1 _ _ (fun _ => hx) (fun _ => hy), cyclicProduct_one]
  have h2 := sum_log_le_of_det_neg (hty _ hM) hsym (fun k => s (g (Fin.ofNat n k)))
    (fun k => t (g (Fin.ofNat n k))) (fun k => hs _) (fun k => ht _) n (NeZero.pos n)
    (by rw [ofNat_self, ofNat_zero']) (by rw [ofNat_self, ofNat_zero']) (by rwa [hd])
  rw [← cyclicProduct_eq_seg, hρ n s t hs ht,
    sum_range_eq g fun x y => Real.log (specRadius (diagMat x y * M'))] at h2
  simp only [fun i => h1 _ _ (hs i) (ht i)] at h2
  refine ⟨h2.1, fun h => ?_, fun h => h2.2 (exists_ratio_ne g h)⟩
  by_contra hc
  push Not at hc
  exact h.ne (log_cyclic_of_ratio_eq hM hs ht g hc).symm

/-- Section 7.2 for `det M > 0`, for the cyclic product. -/
theorem log_cyclic_of_det_pos (hdet : 0 < M.det) :
    Real.log (specRadius (cyclicProduct M s t g)) ≤
        ∑ i, Real.log (specRadius (diagMat (s i) (t i) * M)) ∧
      (Real.log (specRadius (cyclicProduct M s t g)) <
        ∑ i, Real.log (specRadius (diagMat (s i) (t i) * M)) ↔ ∃ i j, t i / s i ≠ t j / s j) := by
  obtain ⟨M', hsym, hd, hty, -, hρ⟩ := exists_symmetric hM.nonneg hM.off01 hM.off10
  have h1 : ∀ x y, 0 < x → 0 < y → specRadius (diagMat x y * M') = specRadius (diagMat x y * M) :=
    fun x y hx hy => by
      rw [← cyclicProduct_one, hρ 1 _ _ (fun _ => hx) (fun _ => hy), cyclicProduct_one]
  have h2 := log_le_sum_of_det_pos (hty _ hM) hsym (fun k => s (g (Fin.ofNat n k)))
    (fun k => t (g (Fin.ofNat n k))) (fun k => hs _) (fun k => ht _) n (NeZero.pos n)
    (by rw [ofNat_self, ofNat_zero']) (by rw [ofNat_self, ofNat_zero']) (by rwa [hd])
  rw [← cyclicProduct_eq_seg, hρ n s t hs ht,
    sum_range_eq g fun x y => Real.log (specRadius (diagMat x y * M'))] at h2
  simp only [fun i => h1 _ _ (hs i) (ht i)] at h2
  refine ⟨h2.1, fun h => ?_, fun h => h2.2 (exists_ratio_ne g h)⟩
  by_contra hc
  push Not at hc
  exact h.ne (log_cyclic_of_ratio_eq hM hs ht g hc)

end OneLetter

/-! ### The upper end for `det M < 0` -/

/-- Proposition 2.1 (a) for two factors. -/
theorem pair_value_le {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 < M a b) {s t s' t' p q : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t') (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    pot M p q + pot M q p + (site s t p + site s' t' q) ≤
      Real.log (specRadius (diagMat s t * M * diagMat s' t' * M)) := by
  have h := value_le hM ![s, s'] ![t, t'] (by intro i; fin_cases i <;> simpa)
    (by intro i; fin_cases i <;> simpa) 1 ![p, q] (by intro i; fin_cases i <;> simpa)
  rw [cyclicProduct_two] at h
  simpa [cycSum, Fin.sum_univ_two] using h

/-- Section 7.3 for a positive symmetric matrix. -/
theorem log_le_opposite_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 < M a b)
    (hsym : M 1 0 = M 0 1) (hdet : M.det < 0) {n : ℕ} [NeZero n] {s t : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hrank : Monotone fun i => t i / s i)
    (g : Equiv.Perm (Fin n)) :
    Real.log (specRadius (cyclicProduct M s t g)) ≤ ∑ i, 1 / 2 * Real.log (specRadius
      (diagMat (s i) (t i) * M * diagMat (s (Fin.rev i)) (t (Fin.rev i)) * M)) := by
  obtain ⟨P, hP, h1⟩ := exists_value hM s t hs ht g
  have h2 := site_sum_sort s t hs ht hrank P
  set Q : Fin n → ℝ := fun i => P (Tuple.sort P i) with hQdef
  have hQ : ∀ i, Q i ∈ Set.Ioo (0 : ℝ) 1 := fun i => hP _
  have hmono : Monotone Q := Tuple.monotone_sort P
  set g₂ := g.trans (Tuple.sort P).symm
  have h3 : cycSum (fun i j => pot M (P i) (P j)) g ≤ ∑ i, pot M (Q i) (Q (Fin.rev i)) := by
    rw [cycSum_relabel (pot M) P (Tuple.sort P) g]
    have h4 : cycSum (fun i j => pot M (Q i) (Q j)) g₂ =
        ∑ i, pot M (Q i) (Q (((g₂.symm.trans (Equiv.addRight 1)).trans g₂) i)) := by
      rw [cycSum, ← Equiv.sum_comp g₂ fun i =>
        pot M (Q i) (Q (((g₂.symm.trans (Equiv.addRight 1)).trans g₂) i))]
      simp
    refine (le_of_eq h4).trans (sum_le_opposite (fun i j => pot M (Q i) (Q j)) ?_ _)
    intro i i' j j' hi hj
    exact pot_four_point_neg hM hdet (hQ _) (hQ _) (hQ _) (hQ _) (hmono hi) (hmono hj)
  have h5 : ∀ i, pot M (Q i) (Q (Fin.rev i)) + pot M (Q (Fin.rev i)) (Q i) +
      (site (s i) (t i) (Q i) + site (s (Fin.rev i)) (t (Fin.rev i)) (Q (Fin.rev i))) ≤
      Real.log (specRadius
        (diagMat (s i) (t i) * M * diagMat (s (Fin.rev i)) (t (Fin.rev i)) * M)) := fun i =>
    pair_value_le hM (hs _) (ht _) (hs _) (ht _) (hQ _) (hQ _)
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  simp only [Finset.sum_add_distrib] at h6
  have r1 : ∑ i, pot M (Q (Fin.rev i)) (Q i) = ∑ i, pot M (Q i) (Q (Fin.rev i)) :=
    Finset.sum_congr rfl fun i _ => pot_symm hsym _ _
  have r2 : ∑ i, site (s (Fin.rev i)) (t (Fin.rev i)) (Q (Fin.rev i)) = ∑ i, site (s i) (t i) (Q i) :=
    Equiv.sum_comp Fin.revPerm fun i => site (s i) (t i) (Q i)
  rw [r1, r2] at h6
  rw [← Finset.mul_sum]
  linarith

theorem tendsto_specRadius {X : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hX : Continuous X)
    (h : ∀ e, 0 ≤ e → ∀ a b, 0 ≤ X e a b) :
    Tendsto (fun e => specRadius (X e)) (𝓝[>] 0) (𝓝 (specRadius (X 0))) := by
  have hc : Continuous fun e => ((X e).trace + √((X e).trace ^ 2 - 4 * (X e).det)) / 2 := by
    have h1 := hX.matrix_trace
    have h2 := hX.matrix_det
    fun_prop
  rw [specRadius_eq _ (h 0 le_rfl)]
  refine Tendsto.congr' ?_ ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (specRadius_eq _ (h e (le_of_lt he))).symm

theorem continuous_cyclicProduct {n : ℕ} (s t : Fin n → ℝ) (g : Equiv.Perm (Fin n)) :
    Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => cyclicProduct M s t g := by
  simp only [cyclicProduct, List.ofFn_eq_map]
  exact continuous_list_prod _ fun k _ => continuous_const.matrix_mul continuous_id

/-- Section 7.3 (Lemmas 7.3 to 7.5 together) for every matrix of a type; the reduction to positive
matrices is the limit argument of Section 5. -/
theorem log_cyclic_le_opposite {i₀ : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i₀ M)
    (hdet : M.det < 0) {n : ℕ} [NeZero n] {s t : Fin n → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hrank : Monotone fun i => t i / s i) (g : Equiv.Perm (Fin n)) :
    Real.log (specRadius (cyclicProduct M s t g)) ≤ ∑ i, 1 / 2 * Real.log (specRadius
      (diagMat (s i) (t i) * M * diagMat (s (Fin.rev i)) (t (Fin.rev i)) * M)) := by
  have step : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, 0 < M a b) → M.det < 0 →
      Real.log (specRadius (cyclicProduct M s t g)) ≤ ∑ i, 1 / 2 * Real.log (specRadius
        (diagMat (s i) (t i) * M * diagMat (s (Fin.rev i)) (t (Fin.rev i)) * M)) := by
    intro M hM hd
    obtain ⟨M', hsym, hd', -, hpos, hρ⟩ := exists_symmetric (fun a b => (hM a b).le) (hM 0 1) (hM 1 0)
    have h := log_le_opposite_of_pos (hpos hM) hsym (by rwa [hd']) hs ht hrank g
    rw [hρ n s t hs ht] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [← cyclicProduct_two, hρ 2 _ _ (by intro j; fin_cases j <;> simp [hs])
      (by intro j; fin_cases j <;> simp [ht]), cyclicProduct_two]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1
  let Me : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun e => M + e • J
  have hMe : Continuous Me := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Me 0 = M := by simp [Me]
  have hval : ∀ e a b, Me e a b = M a b + e := fun e a b => by simp [Me, J]
  have hnn : ∀ e, 0 ≤ e → ∀ a b, 0 ≤ Me e a b := fun e he a b => by
    rw [hval]; exact add_nonneg (hM.nonneg a b) he
  have lim : ∀ (m : ℕ) [NeZero m] (s t : Fin m → ℝ), (∀ i, 0 < s i) → (∀ i, 0 < t i) →
      ∀ g : Equiv.Perm (Fin m),
      Tendsto (fun e => Real.log (specRadius (cyclicProduct (Me e) s t g))) (𝓝[>] 0)
        (𝓝 (Real.log (specRadius (cyclicProduct M s t g)))) := by
    intro m _ s t hs ht g
    have h1 := tendsto_specRadius ((continuous_cyclicProduct s t g).comp hMe)
      fun e he => cyclicProduct_nonneg s t hs ht (hnn e he) g
    simp only [Function.comp_def, h0] at h1
    exact h1.log (cyclicProduct_ty hM hs ht g).specRadius_pos.ne'
  have lim2 : Tendsto (fun e => ∑ i, 1 / 2 * Real.log (specRadius
      (diagMat (s i) (t i) * Me e * diagMat (s (Fin.rev i)) (t (Fin.rev i)) * Me e))) (𝓝[>] 0)
      (𝓝 (∑ i, 1 / 2 * Real.log (specRadius
        (diagMat (s i) (t i) * M * diagMat (s (Fin.rev i)) (t (Fin.rev i)) * M)))) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    simp only [← cyclicProduct_two]
    exact lim 2 _ _ (by intro j; fin_cases j <;> simp [hs]) (by intro j; fin_cases j <;> simp [ht]) 1
  refine le_of_tendsto_of_tendsto (lim n s t hs ht g) lim2 ?_
  have hgd : ∀ᶠ e in 𝓝[>] (0 : ℝ), (Me e).det < 0 := by
    have hc : Continuous fun e => (Me e).det := hMe.matrix_det
    have : Set.Iio (0 : ℝ) ∈ 𝓝 ((Me 0).det) := isOpen_Iio.mem_nhds (by rw [h0]; exact hdet)
    exact nhdsWithin_le_nhds (hc.continuousAt this)
  filter_upwards [hgd, self_mem_nhdsWithin] with e he hpos
  refine step _ (fun a b => ?_) he
  rw [hval]
  exact add_pos_of_nonneg_of_pos (hM.nonneg a b) hpos

end SignDetDecidesCyclicOrderMaximizesSpectral
