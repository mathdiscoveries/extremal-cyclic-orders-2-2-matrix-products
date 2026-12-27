/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Instances.Matrix
public import SignDetDecidesCyclicOrderMaximizesSpectral.Cycles
public import SignDetDecidesCyclicOrderMaximizesSpectral.Potential

/-!
# Part A: the extremal cyclic order

Throughout, `M` is a nonnegative 2 by 2 matrix, `n ≥ 3`, and `D_i = diag(s_i, t_i)` for `i` in `Fin n` has
positive entries. The file proves that the trace and the spectral radius of the cyclic product depend
only on the pairs of neighbours, that both are maximal at `C-` if `det M < 0` and at `C+` if `det M > 0`,
when `t_i / s_i` is nondecreasing in `i`, and that neither depends on the arrangement if `det M = 0`. It
also proves the four-letter identity, for every real `M` and all real `s_a, t_a, s_b, t_b`, and the strict
inequalities that follow from it when `M` is nonnegative, `s_a, t_a, s_b, t_b` are positive, `β γ > 0`,
`det M ≠ 0` and the ratios `t_a / s_a`, `t_b / s_b` differ.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix Filter Topology

theorem list_prod_nonneg (l : List (Matrix (Fin 2) (Fin 2) ℝ)) (h : ∀ X ∈ l, ∀ a b, 0 ≤ X a b) :
    ∀ a b, 0 ≤ l.prod a b := by
  induction l with
  | nil => intro a b; rw [List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | cons X l ih =>
    intro a b
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (h X (by simp) a c)
      (ih (fun Y hY => h Y (by simp [hY])) c b)

theorem diagMat_mul_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 ≤ M a b) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (a b : Fin 2) : 0 ≤ (diagMat s t * M) a b := by
  fin_cases a
  · simp only [Fin.zero_eta, diagMat_mul_zero]; exact mul_nonneg hs.le (hM _ _)
  · simp only [Fin.mk_one, diagMat_mul_one]; exact mul_nonneg ht.le (hM _ _)

section Prod

variable {n : ℕ} (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)

include hs ht in
theorem cyclicProduct_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 ≤ M a b)
    (g : Equiv.Perm (Fin n)) : ∀ a b, 0 ≤ cyclicProduct M s t g a b := by
  apply list_prod_nonneg
  intro X hX
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hX
  exact diagMat_mul_nonneg hM (hs _) (ht _)

theorem cyclicProduct_det (M : Matrix (Fin 2) (Fin 2) ℝ) (g : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g).det = ∏ i, (diagMat (s i) (t i) * M).det := by
  rw [cyclicProduct, ← Matrix.coe_detMonoidHom, map_list_prod, List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp g fun i => (diagMat (s i) (t i) * M).det

include hs ht in
/-- Lemma 1.2 (b) for cyclic products. -/
theorem trace_and_radius_le {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 ≤ M a b)
    (g g' : Equiv.Perm (Fin n))
    (h : (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) :=
  ⟨h, (specRadius_le_iff _ _ (cyclicProduct_nonneg s t hs ht hM g')
    (cyclicProduct_nonneg s t hs ht hM g)
    (by rw [cyclicProduct_det, cyclicProduct_det])).2 h⟩

end Prod

section Value

variable {n : ℕ} [NeZero n]

theorem ofNat_val' (k : Fin n) : Fin.ofNat n (k : ℕ) = k := by simp

theorem ofNat_val_succ (k : Fin n) : Fin.ofNat n ((k : ℕ) + 1) = k + 1 := by
  apply Fin.ext
  rw [val_add_one]
  have := k.isLt
  simp only [Fin.ofNat]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem ofNat_self : Fin.ofNat n n = 0 := Fin.ext (by simp)

theorem ofNat_zero' : Fin.ofNat n 0 = 0 := Fin.ext (by simp)

theorem cyclicProduct_eq_seg (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : Fin n → ℝ)
    (g : Equiv.Perm (Fin n)) :
    cyclicProduct M s t g =
      seg (fun k => diagMat (s (g (Fin.ofNat n k))) (t (g (Fin.ofNat n k))) * M) 0 n := by
  rw [← ofFn_prod_eq_seg, cyclicProduct]
  simp only [zero_add, ofNat_val']

variable {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 < M a b) (s t : Fin n → ℝ)
  (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (g : Equiv.Perm (Fin n))

include hM hs ht

/-- Proposition 2.1 (b), with the maximising sequence indexed by the matrices. -/
theorem exists_value : ∃ P : Fin n → ℝ, (∀ i, P i ∈ Set.Ioo (0 : ℝ) 1) ∧
    Real.log (specRadius (cyclicProduct M s t g)) ≤
      cycSum (fun i j => pot M (P i) (P j)) g + ∑ i, site (s i) (t i) (P i) := by
  obtain ⟨p, hp, hpn, h⟩ := exists_value_eq_log hM (fun k => s (g (Fin.ofNat n k)))
    (fun k => t (g (Fin.ofNat n k))) (fun k => hs _) (fun k => ht _) n (NeZero.pos n)
  refine ⟨fun i => p (g.symm i), fun i => hp _ (g.symm i).isLt.le, ?_⟩
  rw [cyclicProduct_eq_seg]
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_range, Finset.sum_add_distrib, cycSum, ← Equiv.sum_comp g fun i =>
    site (s i) (t i) (p (g.symm i))]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [val_add_one]
    split_ifs with h
    · rw [h, hpn]
    · rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply, ofNat_val']

/-- Proposition 2.1 (a), with the test sequence indexed by the matrices. -/
theorem value_le (P : Fin n → ℝ) (hP : ∀ i, P i ∈ Set.Ioo (0 : ℝ) 1) :
    cycSum (fun i j => pot M (P i) (P j)) g + ∑ i, site (s i) (t i) (P i) ≤
      Real.log (specRadius (cyclicProduct M s t g)) := by
  have h := value_le_log hM (fun k => s (g (Fin.ofNat n k))) (fun k => t (g (Fin.ofNat n k)))
    (fun k => hs _) (fun k => ht _) n (NeZero.pos n) (fun k => P (g (Fin.ofNat n k)))
    (fun k => hP _) (by rw [ofNat_self, ofNat_zero'])
  rw [cyclicProduct_eq_seg]
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_range, Finset.sum_add_distrib, cycSum, ← Equiv.sum_comp g fun i =>
    site (s i) (t i) (P i)]
  simp only [ofNat_val', ofNat_val_succ]

end Value

/-! ### Reductions -/

section Reduce

variable {n : ℕ} [NeZero n] (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)

omit [NeZero n] in
/-- Lemma 1.1, as a conjugation by `diag(1, c)`. -/
theorem cyclicProduct_conj (M : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ} (hc : c ≠ 0)
    (g : Equiv.Perm (Fin n)) :
    (cyclicProduct (diagMat 1 c * M * diagMat 1 (1 / c)) s t g).trace =
      (cyclicProduct M s t g).trace := by
  have h1 : diagMat 1 (1 / c) * diagMat 1 c = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [diagMat, hc]
  have h2 : diagMat 1 c * diagMat 1 (1 / c) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [diagMat, hc]
  have hcomm : ∀ x y : ℝ, diagMat x y * diagMat 1 c = diagMat 1 c * diagMat x y := fun x y => by
    ext a b; fin_cases a <;> fin_cases b <;> simp [diagMat, mul_comm]
  have hlist : ∀ l : List (Fin n),
      (l.map fun k => diagMat (s (g k)) (t (g k)) * (diagMat 1 c * M * diagMat 1 (1 / c))).prod =
        diagMat 1 c * (l.map fun k => diagMat (s (g k)) (t (g k)) * M).prod *
          diagMat 1 (1 / c) := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.map_nil, List.prod_nil, mul_one, h2]
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      calc _ = diagMat (s (g k)) (t (g k)) * diagMat 1 c * M * (diagMat 1 (1 / c) * diagMat 1 c) *
            (l.map fun k => diagMat (s (g k)) (t (g k)) * M).prod * diagMat 1 (1 / c) := by
              simp only [mul_assoc]
        _ = _ := by rw [h1, hcomm, mul_one]; simp only [mul_assoc]
  rw [cyclicProduct, cyclicProduct, List.ofFn_eq_map, List.ofFn_eq_map, hlist, Matrix.trace_mul_comm,
    ← mul_assoc, h1, one_mul]

omit [NeZero n] in
/-- The trace is continuous in `M`, which is what the reduction to positive matrices uses. -/
theorem continuous_trace (g : Equiv.Perm (Fin n)) :
    Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => (cyclicProduct M s t g).trace := by
  simp only [cyclicProduct, List.ofFn_eq_map]
  exact (continuous_list_prod _ fun k _ => continuous_const.matrix_mul continuous_id).matrix_trace

include hs ht

/-- The passage of Section 5 from positive symmetric matrices to nonnegative ones, for any open condition
on the determinant. -/
theorem trace_le_of_cmp (good : ℝ → Prop) (hopen : IsOpen {x | good x}) (g g' : Equiv.Perm (Fin n))
    (hcmp : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, 0 < M a b) → M 1 0 = M 0 1 → good M.det →
      ∀ P : Fin n → ℝ, (∀ i, P i ∈ Set.Ioo (0 : ℝ) 1) →
        ∃ Q : Fin n → ℝ, (∀ i, Q i ∈ Set.Ioo (0 : ℝ) 1) ∧
          cycSum (fun i j => pot M (P i) (P j)) g' + ∑ i, site (s i) (t i) (P i) ≤
            cycSum (fun i j => pot M (Q i) (Q j)) g + ∑ i, site (s i) (t i) (Q i))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ a b, 0 ≤ M a b) (hgood : good M.det) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace := by
  have step1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, 0 < M a b) → M 1 0 = M 0 1 → good M.det →
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace := by
    intro M hM hsym hg
    obtain ⟨P, hP, h1⟩ := exists_value hM s t hs ht g'
    obtain ⟨Q, hQ, h2⟩ := hcmp M hM hsym hg P hP
    have h3 := value_le hM s t hs ht g Q hQ
    have hpos : ∀ g, 0 < specRadius (cyclicProduct M s t g) := fun g => by
      rw [cyclicProduct_eq_seg]
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
      rw [show seg (fun k => diagMat (s (g (Fin.ofNat n k))) (t (g (Fin.ofNat n k))) * M) 0 n =
        seg (fun k => diagMat (s (g (Fin.ofNat n k))) (t (g (Fin.ofNat n k))) * M) 0 (m + 1) by
          congr 1]
      exact (seg_ty (i := 0) _ (m + 1) (fun k _ => (Ty.of_pos 0 hM).diagMat_mul (hs _) (ht _)) m 0
        (by omega)).specRadius_pos
    have hM' := fun a b => (hM a b).le
    rw [← specRadius_le_iff _ _ (cyclicProduct_nonneg s t hs ht hM' g')
      (cyclicProduct_nonneg s t hs ht hM' g) (by rw [cyclicProduct_det, cyclicProduct_det]),
      ← Real.log_le_log_iff (hpos g') (hpos g)]
    linarith
  have step2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, 0 < M a b) → good M.det →
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace := by
    intro M hM hg
    have h01 := hM 0 1
    have h10 := hM 1 0
    have hc : 0 < √(M 0 1 / M 1 0) := Real.sqrt_pos.2 (div_pos h01 h10)
    set c := √(M 0 1 / M 1 0) with hcdef
    have hcc : c * c = M 0 1 / M 1 0 := Real.mul_self_sqrt (div_pos h01 h10).le
    have e : diagMat 1 c * M * diagMat 1 (1 / c) = !![M 0 0, M 0 1 / c; c * M 1 0, M 1 1] := by
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, diagMat_mul_zero, diagMat_mul_one] <;>
        simp [diagMat] <;> field_simp
    rw [← cyclicProduct_conj s t M hc.ne' g, ← cyclicProduct_conj s t M hc.ne' g']
    apply step1
    · rw [e]
      have := hM 0 0
      have := hM 1 1
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> positivity
    · rw [e]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      rw [eq_div_iff hc.ne']
      calc c * M 1 0 * c = c * c * M 1 0 := by ring
        _ = M 0 1 := by rw [hcc]; field_simp
    · have : (diagMat 1 c * M * diagMat 1 (1 / c)).det = M.det := by
        rw [e, Matrix.det_fin_two_of, Matrix.det_fin_two]
        field_simp
      rwa [this]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1
  let Me : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun e => M + e • J
  have hMe : Continuous Me := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Me 0 = M := by simp [Me]
  have lim : ∀ g, Tendsto (fun e => (cyclicProduct (Me e) s t g).trace) (𝓝[>] 0)
      (𝓝 (cyclicProduct M s t g).trace) := fun g => by
    have := ((continuous_trace s t g).comp hMe).tendsto 0
    simp only [Function.comp_def, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (lim g') (lim g) ?_
  have hgd : ∀ᶠ e in 𝓝[>] (0 : ℝ), good (Me e).det := by
    have hc : Continuous fun e => (Me e).det := hMe.matrix_det
    have : {x | good x} ∈ 𝓝 ((Me 0).det) := hopen.mem_nhds (by rw [h0]; exact hgood)
    exact nhdsWithin_le_nhds (hc.continuousAt this)
  filter_upwards [hgd, self_mem_nhdsWithin] with e he hpos
  refine step2 _ (fun a b => ?_) he
  have : (0 : ℝ) < e := hpos
  simp only [Me, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  linarith [hM a b]

omit [NeZero n] in
/-- The rearrangement step of Section 5 (Fact 0.6): sorting the values `P` does not lower the second
sum. -/
theorem site_sum_sort (hrank : Monotone fun i => t i / s i) (P : Fin n → ℝ) :
    ∑ i, site (s i) (t i) (P i) ≤ ∑ i, site (s i) (t i) (P (Tuple.sort P i)) := by
  have hsite : ∀ i p, site (s i) (t i) p =
      Real.log (s i) + Real.log (t i / s i) * p - Real.binEntropy p := fun i p => by
    rw [site, Real.log_div (ht i).ne' (hs i).ne']; ring
  simp only [hsite, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i, Real.binEntropy (P (Tuple.sort P i)) = ∑ i, Real.binEntropy (P i) :=
    Equiv.sum_comp (Tuple.sort P) fun i => Real.binEntropy (P i)
  have hmono : Monovary (fun i => Real.log (t i / s i)) (P ∘ Tuple.sort P) := by
    apply Monotone.monovary _ (Tuple.monotone_sort P)
    intro i j hij
    exact Real.log_le_log (div_pos (ht i) (hs i)) (hrank hij)
  have h2 := hmono.sum_mul_comp_perm_le_sum_mul (σ := (Tuple.sort P).symm)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
  linarith

omit hs ht in
theorem cycSum_relabel (c : ℝ → ℝ → ℝ) (P : Fin n → ℝ) (σ g : Equiv.Perm (Fin n)) :
    cycSum (fun i j => c (P i) (P j)) g =
      cycSum (fun i j => c (P (σ i)) (P (σ j))) (g.trans σ.symm) := by
  simp [cycSum]

end Reduce

/-! ### The statements of Part A -/

section Main

variable (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
  (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)

include hM hn hs ht

theorem cycle_determines (g g' : Equiv.Perm (Fin n))
    (hg : ∀ i j, Neighbours g i j ↔ Neighbours g' i j) :
    (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
    specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g') := by
  have key : ∀ g g' : Equiv.Perm (Fin n), (∀ i j, Neighbours g i j ↔ Neighbours g' i j) →
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace := by
    intro g g' hg
    refine trace_le_of_cmp s t hs ht (fun _ => True) (by simp) g g' ?_ M hM trivial
    intro M' _ hsym _ P hP
    refine ⟨P, hP, le_of_eq ?_⟩
    rw [cycSum_congr hn (fun i j => pot M' (P i) (P j)) (fun i j => pot_symm hsym _ _) g g' hg]
  have h1 := trace_and_radius_le s t hs ht hM g g' (key g g' hg)
  have h2 := trace_and_radius_le s t hs ht hM g' g (key g' g fun i j => (hg i j).symm)
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩

theorem max_det_neg (hrank : Monotone fun i => t i / s i) (hdet : M.det < 0)
    (g : Equiv.Perm (Fin n)) (hg : IsCMinus g) (g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) := by
  apply trace_and_radius_le s t hs ht hM
  refine trace_le_of_cmp s t hs ht (fun x => x < 0) isOpen_Iio g g' ?_ M hM hdet
  intro M' hM' hsym hd P hP
  refine ⟨fun i => P (Tuple.sort P i), fun i => hP _,
    add_le_add ?_ (site_sum_sort s t hs ht hrank P)⟩
  rw [cycSum_relabel (pot M') P (Tuple.sort P) g']
  refine sum_le_of_isCMinus hn _ (fun i j => pot_symm hsym _ _) ?_ g _ hg
  intro i i' j j' hi hj
  exact pot_four_point_neg hM' hd (hP _) (hP _) (hP _) (hP _) (Tuple.monotone_sort P hi)
    (Tuple.monotone_sort P hj)

theorem max_det_pos (hrank : Monotone fun i => t i / s i) (hdet : 0 < M.det)
    (g : Equiv.Perm (Fin n)) (hg : IsCPlus g) (g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) := by
  apply trace_and_radius_le s t hs ht hM
  refine trace_le_of_cmp s t hs ht (fun x => 0 < x) isOpen_Ioi g g' ?_ M hM hdet
  intro M' hM' hsym hd P hP
  refine ⟨fun i => P (Tuple.sort P i), fun i => hP _,
    add_le_add ?_ (site_sum_sort s t hs ht hrank P)⟩
  rw [cycSum_relabel (pot M') P (Tuple.sort P) g']
  refine sum_le_of_isCPlus hn _ (fun i j => pot_symm hsym _ _) ?_ g _ hg
  intro i i' j j' hi hj
  exact pot_four_point_pos hM' hd (hP _) (hP _) (hP _) (hP _) (Tuple.monotone_sort P hi)
    (Tuple.monotone_sort P hj)

omit hn hs ht hM [NeZero n] in
/-- The factorisation behind Part A (iii). -/
theorem trace_prod_of_det_zero (hdet : M.det = 0) (x y : ℝ) :
    ∀ l : List (ℝ × ℝ), diagMat x y * M * (l.map fun z => diagMat z.1 z.2 * M).prod =
      (l.map fun z => (diagMat z.1 z.2 * M).trace).prod • (diagMat x y * M) := by
  have h : ∀ z : ℝ × ℝ, diagMat x y * M * (diagMat z.1 z.2 * M) =
      (diagMat z.1 z.2 * M).trace • (diagMat x y * M) := by
    intro z
    rw [Matrix.det_fin_two] at hdet
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.smul_apply]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, diagMat_mul_zero, diagMat_mul_one, smul_eq_mul]
    · linear_combination (-x * z.2) * hdet
    · ring_nf
    · ring_nf
    · linear_combination (-y * z.1) * hdet
  intro l
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h, Matrix.smul_mul, ih, smul_smul, List.map_cons,
      List.prod_cons]

theorem indep_det_zero (hdet : M.det = 0) (g g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
    specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g') := by
  have key : ∀ g : Equiv.Perm (Fin n),
      (cyclicProduct M s t g).trace = ∏ i, (diagMat (s i) (t i) * M).trace := by
    intro g
    rw [← Equiv.prod_comp g, ← List.prod_ofFn, cyclicProduct]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have h := trace_prod_of_det_zero M hdet (s (g 0)) (t (g 0))
      (List.ofFn fun i : Fin m => (s (g i.succ), t (g i.succ)))
    rw [List.map_ofFn, List.map_ofFn] at h
    simp only [Function.comp_def] at h
    rw [h, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have h1 : (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace := by rw [key, key]
  exact ⟨h1, specRadius_congr _ _ (cyclicProduct_nonneg s t hs ht hM g)
    (cyclicProduct_nonneg s t hs ht hM g') (by rw [cyclicProduct_det, cyclicProduct_det]) h1⟩

end Main

theorem four_letter (M : Matrix (Fin 2) (Fin 2) ℝ) (sa ta sb tb : ℝ) :
    (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace -
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace =
      -M.det * (M 0 1 * M 1 0) * (sa * tb - sb * ta) ^ 2 := by
  have hA : diagMat sa ta * M = !![sa * M 0 0, sa * M 0 1; ta * M 1 0, ta * M 1 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, diagMat_mul_zero, diagMat_mul_one] <;> rfl
  have hB : diagMat sb tb * M = !![sb * M 0 0, sb * M 0 1; tb * M 1 0, tb * M 1 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, diagMat_mul_zero, diagMat_mul_one] <;> rfl
  have e1 : diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M =
      (diagMat sa ta * M) * (diagMat sb tb * M) * ((diagMat sa ta * M) * (diagMat sb tb * M)) := by
    simp only [mul_assoc]
  have e2 : diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M =
      (diagMat sa ta * M) * (diagMat sa ta * M) * ((diagMat sb tb * M) * (diagMat sb tb * M)) := by
    simp only [mul_assoc]
  rw [e1, e2, hA, hB, Matrix.det_fin_two]
  simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  ring

theorem sign_exact (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hoff : 0 < M 0 1 * M 1 0) (sa ta sb tb : ℝ) (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb)
    (htb : 0 < tb) (hne : ta / sa ≠ tb / sb) :
    (0 < M.det →
      (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace ∧
      specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M) <
        specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M)) ∧
    (M.det < 0 →
      (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace ∧
      specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M) <
        specRadius
          (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M)) := by
  have hid := four_letter M sa ta sb tb
  have hsq : 0 < (sa * tb - sb * ta) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro h
    apply hne
    rw [div_eq_div_iff hsa.ne' hsb.ne']
    linarith
  have hA := diagMat_mul_nonneg hM hsa hta
  have hB := diagMat_mul_nonneg hM hsb htb
  have n1 : ∀ i j, 0 ≤ (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M *
      diagMat sb tb * M) i j := by
    have := list_prod_nonneg [diagMat sa ta * M, diagMat sb tb * M, diagMat sa ta * M,
      diagMat sb tb * M] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro X (rfl | rfl | rfl | rfl) <;> assumption)
    simpa only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using this
  have n2 : ∀ i j, 0 ≤ (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M *
      diagMat sb tb * M) i j := by
    have := list_prod_nonneg [diagMat sa ta * M, diagMat sa ta * M, diagMat sb tb * M,
      diagMat sb tb * M] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro X (rfl | rfl | rfl | rfl) <;> assumption)
    simpa only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using this
  have hd : (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).det =
      (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).det := by
    simp only [Matrix.det_mul]; ring
  constructor
  · intro h
    have : (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace := by
      have := mul_pos (mul_pos h hoff) hsq
      linarith
    exact ⟨this, specRadius_lt _ _ n1 n2 hd this⟩
  · intro h
    have : (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace := by
      have := mul_pos (mul_pos (neg_pos.2 h) hoff) hsq
      linarith
    exact ⟨this, specRadius_lt _ _ n2 n1 hd.symm this⟩

/-- For four matrices `a, a, b, b` the cycle `C-` is `a, b, a, b`. -/
theorem four_minus (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j) (sa ta sb tb : ℝ)
    (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb) (htb : 0 < tb) (g : Equiv.Perm (Fin 4))
    (hg : IsCMinus g) :
    (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace =
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace ∧
      specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g) =
        specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M) := by
  have h0 : IsCMinus (Equiv.swap (1 : Fin 4) 2) := by unfold IsCMinus Neighbours; decide
  have h := cycle_determines M hM 4 (by norm_num) ![sa, sa, sb, sb] ![ta, ta, tb, tb]
    (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa) g
    (Equiv.swap (1 : Fin 4) 2)
    (neighbours_congr (by norm_num) fun i j hij => by rw [hg i j hij, h0 i j hij])
  have e : cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] (Equiv.swap (1 : Fin 4) 2) =
      diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M := by
    have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have e3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    have l : (List.finRange 4) = [0, 1, 2, 3] := by decide
    rw [cyclicProduct, List.ofFn_eq_map, l]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, e0, e1, e2, e3, mul_one,
      ← mul_assoc]
    rfl
  rw [e] at h
  exact h

/-- For four matrices `a, a, b, b` the cycle `C+` is `a, a, b, b`. -/
theorem four_plus (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j) (sa ta sb tb : ℝ)
    (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb) (htb : 0 < tb) (g : Equiv.Perm (Fin 4))
    (hg : IsCPlus g) :
    (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace =
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace ∧
      specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g) =
        specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M) := by
  have h0 : IsCPlus (Equiv.swap (0 : Fin 4) 1) := by unfold IsCPlus Neighbours; decide
  have h := cycle_determines M hM 4 (by norm_num) ![sa, sa, sb, sb] ![ta, ta, tb, tb]
    (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa) g
    (Equiv.swap (0 : Fin 4) 1)
    (neighbours_congr (by norm_num) fun i j hij => by rw [hg i j hij, h0 i j hij])
  have e : cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] (Equiv.swap (0 : Fin 4) 1) =
      diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M := by
    have e0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have e1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have e2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have e3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    have l : (List.finRange 4) = [0, 1, 2, 3] := by decide
    rw [cyclicProduct, List.ofFn_eq_map, l]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, e0, e1, e2, e3, mul_one,
      ← mul_assoc]
    rfl
  rw [e] at h
  exact h

end SignDetDecidesCyclicOrderMaximizesSpectral
