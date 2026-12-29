/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.List.NodupEquivFin
public import SignDetDecidesCyclicOrderMaximizesSpectral.Defs

/-!
# The two cycles, and sums over the edges of a cycle

For `n ≥ 3` this file shows that the cycles `C-` and `C+` exist, that the sum of a symmetric function `c`
over consecutive entries of a cyclic arrangement depends only on its pairs of neighbours, and that

* `sum_le_of_isCMinus`: the sum is largest at `C-` if `c i j + c i' j' ≤ c i j' + c i' j` whenever
  `i ≤ i'` and `j ≤ j'`, equal indices included;
* `sum_le_of_isCPlus`: the sum is largest at `C+` if the reverse inequality holds.

Both follow from one statement about paths, `path_le`, by reversing a piece of the path at each step. Here
indices are numbered from `0`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

/-! ### Paths -/

/-- The sum of `f` over consecutive entries of the path from `a` through `w` to `b`. -/
def pathSum (f : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℕ → ℝ
  | a, [], b => f a b
  | a, x :: w, b => f a x + pathSum f x w b

theorem pathSum_append (f : ℕ → ℕ → ℝ) (x b : ℕ) (r : List ℕ) :
    ∀ (p : List ℕ) (a : ℕ), pathSum f a (p ++ x :: r) b = pathSum f a p x + pathSum f x r b
  | [], a => rfl
  | y :: p, a => by
    simp only [List.cons_append, pathSum]
    rw [pathSum_append f x b r p y]; ring

theorem pathSum_reverse (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (b : ℕ) :
    ∀ (w : List ℕ) (a : ℕ), pathSum f b w.reverse a = pathSum f a w b
  | [], a => hf b a
  | y :: w, a => by
    rw [List.reverse_cons, pathSum_append, pathSum_reverse f hf b w y]
    simp only [pathSum]
    rw [hf y a]; ring

/-- The exchange step of Section 4: the piece of the path that ends in `m` is reversed, which makes `m`
the neighbour of the end point `a`. -/
theorem pathSum_exchange (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (a b m : ℕ) (p r : List ℕ)
    (h : ∀ x ∈ p, ∀ y, y ∈ r ∨ y = b → f a x + f m y ≤ f a m + f x y) :
    pathSum f a (p ++ m :: r) b ≤ f a m + pathSum f m (p.reverse ++ r) b := by
  rw [pathSum_append]
  cases p with
  | nil => simp [pathSum]
  | cons x p =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, pathSum_append,
      pathSum_reverse f hf m p x]
    simp only [pathSum]
    have key : f a x + pathSum f m r b ≤ f a m + pathSum f x r b := by
      cases r with
      | nil => exact h x (by simp) b (Or.inr rfl)
      | cons y r =>
        simp only [pathSum]
        linarith [h x (by simp) y (Or.inl (by simp))]
    linarith

/-- The optimal path, with the greedy choice of Section 4 at every step. -/
theorem path_le (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (n : ℕ)
    (h : ∀ j x y, 1 ≤ j → j < x → x < n → j - 1 ≤ y → y < n →
      f (j - 2) x + f j y ≤ f (j - 2) j + f x y) :
    ∀ (m j : ℕ) (w : List ℕ), 1 ≤ j → j + m = n → w.Perm (List.range' j m) →
      pathSum f (j - 2) w (j - 1) ≤
        ∑ i ∈ Finset.range m, f (j + i - 2) (j + i) + f (n - 2) (n - 1) := by
  intro m
  induction m with
  | zero =>
    intro j w _ hn hw
    simp only [List.range'_zero, List.perm_nil] at hw
    subst hw
    simp [pathSum, ← hn]
  | succ m ih =>
    intro j w hj hn hw
    have hmem : ∀ x ∈ w, j ≤ x ∧ x < n := fun x hx => by
      have := hw.mem_iff.1 hx
      rw [List.mem_range'_1] at this
      omega
    have hjw : j ∈ w := hw.mem_iff.2 (by rw [List.mem_range'_1]; omega)
    have hnd : w.Nodup := hw.nodup_iff.2 List.nodup_range'
    obtain ⟨p, r, rfl⟩ := List.append_of_mem hjw
    have hx1 : pathSum f (j - 2) (p ++ j :: r) (j - 1) ≤
        f (j - 2) j + pathSum f j (p.reverse ++ r) (j - 1) := by
      apply pathSum_exchange f hf
      intro x hx y hy
      have hxj : x ≠ j := by
        rintro rfl
        rw [List.nodup_append] at hnd
        exact hnd.2.2 x hx x (by simp) rfl
      have h1 := hmem x (by simp [hx])
      have h2 : j - 1 ≤ y ∧ y < n := by
        rcases hy with hy | rfl
        · have := hmem y (by simp [hy]); omega
        · omega
      exact h j x y hj (by omega) h1.2 h2.1 h2.2
    have hperm : (p.reverse ++ r).reverse.Perm (List.range' (j + 1) m) := by
      refine (List.reverse_perm _).trans (((List.reverse_perm p).append_right r).trans ?_)
      have h1 : (j :: (p ++ r)).Perm (j :: List.range' (j + 1) m) := by
        rw [← List.range'_succ]
        exact List.perm_middle.symm.trans hw
      exact h1.cons_inv
    have hih := ih (j + 1) _ (by omega) (by omega) hperm
    rw [Nat.add_sub_cancel, pathSum_reverse f hf, show j + 1 - 2 = j - 1 by omega] at hih
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range m, f (j + (i + 1) - 2) (j + (i + 1)) =
        ∑ i ∈ Finset.range m, f (j + 1 + i - 2) (j + 1 + i) :=
      Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]
    rw [e]
    simp only [Nat.add_zero]
    linarith

/-! ### Cyclic sums -/

section Sum

variable {n : ℕ} [NeZero n]

theorem val_add_one (k : Fin n) : ((k + 1 : Fin n) : ℕ) = if (k : ℕ) + 1 = n then 0 else (k : ℕ) + 1 := by
  have hk := k.isLt
  rw [Fin.val_add]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Fin.val_one', Nat.mod_eq_of_lt h]
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have : n = 1 := by omega
    subst this
    simp

theorem add_one_ne (hn : 3 ≤ n) (k : Fin n) : k + 1 + 1 ≠ k := by
  intro h
  have h1 := congrArg Fin.val h
  have hk := k.isLt
  rw [val_add_one, val_add_one] at h1
  split_ifs at h1 <;> omega

/-- The sum of `c` over consecutive entries of a cyclic arrangement. -/
def cycSum (c : Fin n → Fin n → ℝ) (g : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k, c (g k) (g (k + 1))

open Classical in
/-- Twice the cyclic sum is the sum over all ordered pairs of neighbours. -/
theorem two_mul_cycSum (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (g : Equiv.Perm (Fin n)) :
    2 * cycSum c g = ∑ i, ∑ j, if Neighbours g i j then c i j else 0 := by
  have h1 : ∀ i j, (if Neighbours g i j then c i j else 0) =
      (if g (g.symm i + 1) = j then c i j else 0) + if g (g.symm j + 1) = i then c i j else 0 := by
    intro i j
    have hiff : Neighbours g i j ↔ g (g.symm i + 1) = j ∨ g (g.symm j + 1) = i := by
      constructor
      · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · left; rw [← h1, Equiv.symm_apply_apply, h2]
        · right; rw [← h1, Equiv.symm_apply_apply, h2]
      · rintro (h | h)
        · exact ⟨g.symm i, Or.inl ⟨g.apply_symm_apply i, h⟩⟩
        · exact ⟨g.symm j, Or.inr ⟨g.apply_symm_apply j, h⟩⟩
    have hnot : ¬ (g (g.symm i + 1) = j ∧ g (g.symm j + 1) = i) := by
      rintro ⟨h1, h2⟩
      apply add_one_ne hn (g.symm i)
      have : g.symm j = g.symm i + 1 := by rw [← h1, Equiv.symm_apply_apply]
      rw [← this]
      rw [← g.symm_apply_apply (g.symm j + 1), h2]
    by_cases a : g (g.symm i + 1) = j <;> by_cases b : g (g.symm j + 1) = i <;>
      simp [hiff, a, b]
    exact absurd ⟨a, b⟩ hnot
  simp only [h1, Finset.sum_add_distrib]
  have e1 : ∑ i, ∑ j, (if g (g.symm i + 1) = j then c i j else 0) = cycSum c g := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [cycSum, ← Equiv.sum_comp g]
    simp
  have e2 : ∑ i, ∑ j, (if g (g.symm j + 1) = i then c i j else 0) = cycSum c g := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [cycSum, ← Equiv.sum_comp g]
    simp [hc]
  rw [e1, e2, two_mul]

theorem cycSum_congr (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (g g' : Equiv.Perm (Fin n)) (h : ∀ i j, Neighbours g i j ↔ Neighbours g' i j) :
    cycSum c g = cycSum c g' := by
  classical
  have h1 := two_mul_cycSum hn c hc g
  have h2 := two_mul_cycSum hn c hc g'
  simp only [h] at h1
  linarith

theorem neighbours_comm (g : Equiv.Perm (Fin n)) (i j : Fin n) :
    Neighbours g i j ↔ Neighbours g j i :=
  exists_congr fun _ => or_comm

theorem neighbours_irrefl (hn : 3 ≤ n) (g : Equiv.Perm (Fin n)) (i : Fin n) : ¬ Neighbours g i i := by
  rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
  · have h := congrArg Fin.val (g.injective (h1.trans h2.symm))
    rw [val_add_one] at h
    have := k.isLt
    split_ifs at h <;> omega

theorem neighbours_congr (hn : 3 ≤ n) {g g' : Equiv.Perm (Fin n)}
    (h : ∀ i j, i < j → (Neighbours g i j ↔ Neighbours g' i j)) (i j : Fin n) :
    Neighbours g i j ↔ Neighbours g' i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · exact iff_of_false (neighbours_irrefl hn g i) (neighbours_irrefl hn g' i)
  · rw [neighbours_comm, neighbours_comm g']; exact h j i hij

/-- A cyclic sum as a path from `0` back to `0`. -/
theorem cycSum_eq_path (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (f : ℕ → ℕ → ℝ)
    (hfc : ∀ i j : Fin n, f i j = c i j) (g : Equiv.Perm (Fin n)) :
    ∃ w : List ℕ, w.Perm (List.range' 1 (n - 1)) ∧ cycSum c g = pathSum f 0 w 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let g' : Equiv.Perm (Fin (m + 1)) := (Equiv.addRight (g.symm 0)).trans g
  have h0 : g' 0 = 0 := by simp [g']
  have hsum : cycSum c g = cycSum c g' := by
    rw [cycSum, cycSum, ← Equiv.sum_comp (Equiv.addRight (g.symm 0))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g', Equiv.trans_apply, Equiv.coe_addRight]
    rw [add_right_comm]
  have gen : ∀ (k : ℕ) (v : ℕ → ℕ), pathSum f (v 0) (List.ofFn fun i : Fin k => v (i + 1)) (v (k + 1)) =
      ∑ i ∈ Finset.range (k + 1), f (v i) (v (i + 1)) := by
    intro k
    induction k with
    | zero => intro v; simp [pathSum]
    | succ k ih =>
      intro v
      rw [List.ofFn_succ, Finset.sum_range_succ']
      simp only [pathSum, Fin.val_zero, Fin.val_succ, zero_add]
      rw [← ih fun i => v (i + 1), add_comm]
  let v : ℕ → ℕ := fun i => (g' (Fin.ofNat (m + 1) i) : ℕ)
  refine ⟨List.ofFn fun i : Fin m => v (i + 1), ?_, ?_⟩
  · have h1 : (List.ofFn fun i : Fin (m + 1) => v i).Perm (List.range (m + 1)) := by
      have : (List.ofFn fun i : Fin (m + 1) => v i) = (List.ofFn g').map Fin.val := by
        rw [List.map_ofFn]
        congr 1
        funext i
        simp [v]
      rw [this, ← List.map_coe_finRange_eq_range]
      apply List.Perm.map
      rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 g'.injective) (List.nodup_finRange _)]
      intro a
      simp only [List.mem_ofFn, List.mem_finRange, iff_true]
      exact g'.surjective a
    rw [List.ofFn_succ, List.range_eq_range', List.range'_succ] at h1
    have hv0 : v ((0 : Fin (m + 1)) : ℕ) = 0 := by
      simp only [v, Fin.val_zero]
      rw [show Fin.ofNat (m + 1) 0 = 0 from rfl, h0]; rfl
    rw [hv0] at h1
    simpa using h1.cons_inv
  · have h2 := gen m v
    have hv0 : v 0 = 0 := by
      simp only [v]
      rw [show Fin.ofNat (m + 1) 0 = 0 from rfl, h0]; rfl
    have hvm : v (m + 1) = 0 := by
      simp only [v]
      rw [show Fin.ofNat (m + 1) (m + 1) = 0 from Fin.ext (by simp), h0]; rfl
    rw [hv0, hvm] at h2
    rw [h2, hsum, cycSum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : Fin.ofNat (m + 1) (k : ℕ) = k := by simp
    have e2 : Fin.ofNat (m + 1) ((k : ℕ) + 1) = k + 1 := by
      apply Fin.ext
      rw [val_add_one]
      have := k.isLt
      simp only [Fin.ofNat]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    simp only [v, e1, e2, hfc]

end Sum

/-! ### The two cycles -/

/-- The label, counted from `0`, at position `k` of the cycle `C+`. -/
def plusFun (n k : ℕ) : ℕ := if 2 * k < n then 2 * k else 2 * (n - k) - 1

/-- The relabelling that carries `C+` to `C-`: it lists `0, n-1, n-2, 1, 2, n-3, n-4, 3, 4, …`, the order in
which Section 3 of the paper places the labels, shifted down by one. -/
def minusFun (n j : ℕ) : ℕ := if j % 4 = 1 ∨ j % 4 = 2 then n - 1 - j / 2 else j / 2

/-- A self-map of `{0, …, n - 1}` given by natural numbers, as a permutation. -/
noncomputable def permOf (n : ℕ) (φ : ℕ → ℕ) (h1 : ∀ k < n, φ k < n)
    (h2 : ∀ k < n, ∀ l < n, φ k = φ l → k = l) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k => ⟨φ k, h1 k k.isLt⟩)
    (Finite.injective_iff_bijective.1 fun k l h =>
      Fin.ext (h2 k k.isLt l l.isLt (congrArg Fin.val h)))

theorem permOf_val {n : ℕ} {φ : ℕ → ℕ} (h1 : ∀ k < n, φ k < n)
    (h2 : ∀ k < n, ∀ l < n, φ k = φ l → k = l) (k : Fin n) : (permOf n φ h1 h2 k : ℕ) = φ k := rfl

noncomputable def plusPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  permOf n (plusFun n) (fun k hk => by unfold plusFun; split_ifs <;> omega)
    (fun k hk l hl h => by unfold plusFun at h; split_ifs at h <;> omega)

noncomputable def minusPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  permOf n (minusFun n) (fun k hk => by unfold minusFun; split_ifs <;> omega)
    (fun k hk l hl h => by unfold minusFun at h; split_ifs at h <;> omega)

section Exist

variable {n : ℕ} [NeZero n]

theorem isCPlus_plusPerm (hn : 3 ≤ n) : IsCPlus (plusPerm n) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hij' : (i : ℕ) < j := hij
  constructor
  · rintro ⟨k, h⟩
    have hk := k.isLt
    simp only [Fin.ext_iff, plusPerm, permOf_val, val_add_one, plusFun] at h
    split_ifs at h <;> omega
  · intro h
    have key : ∃ k < n, (plusFun n k = i ∧ plusFun n (if k + 1 = n then 0 else k + 1) = j) ∨
        (plusFun n k = j ∧ plusFun n (if k + 1 = n then 0 else k + 1) = i) := by
      unfold plusFun
      rcases h with h | h | h
      · rcases Nat.even_or_odd' (i : ℕ) with ⟨m, hm | hm⟩
        · exact ⟨m, by omega, Or.inl (by split_ifs <;> omega)⟩
        · exact ⟨n - (m + 2), by omega, Or.inr (by split_ifs <;> omega)⟩
      · exact ⟨n - 1, by omega, Or.inr (by split_ifs <;> omega)⟩
      · rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
        · exact ⟨m - 1, by omega, Or.inl (by split_ifs <;> omega)⟩
        · exact ⟨m, by omega, Or.inr (by split_ifs <;> omega)⟩
    obtain ⟨k, hk, h⟩ := key
    refine ⟨⟨k, hk⟩, ?_⟩
    simpa only [Fin.ext_iff, plusPerm, permOf_val, val_add_one] using h

theorem isCMinus_minusPerm (hn : 3 ≤ n) : IsCMinus ((plusPerm n).trans (minusPerm n)) := by
  intro i j hij
  obtain ⟨u, rfl⟩ := (minusPerm n).surjective i
  obtain ⟨v, rfl⟩ := (minusPerm n).surjective j
  have h1 : Neighbours ((plusPerm n).trans (minusPerm n)) (minusPerm n u) (minusPerm n v) ↔
      Neighbours (plusPerm n) u v := by
    simp only [Neighbours, Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [h1]
  have hu := u.isLt
  have hv := v.isLt
  have hij' : minusFun n u < minusFun n v := hij
  have e1 : (minusPerm n u : ℕ) = minusFun n u := rfl
  have e2 : (minusPerm n v : ℕ) = minusFun n v := rfl
  rw [e1, e2, Nat.even_iff]
  rcases lt_trichotomy u v with h | h | h
  · rw [isCPlus_plusPerm hn u v h]
    have h' : (u : ℕ) < v := h
    unfold minusFun at hij' ⊢
    split_ifs at hij' ⊢ <;> omega
  · subst h; exact absurd hij' (lt_irrefl _)
  · rw [neighbours_comm, isCPlus_plusPerm hn v u h]
    have h' : (v : ℕ) < u := h
    unfold minusFun at hij' ⊢
    split_ifs at hij' ⊢ <;> omega

end Exist

/-! ### Maximality -/

section Max

variable {n : ℕ} [NeZero n]

/-- The cyclic sum of the arrangement `C+`. -/
theorem cycSum_plus (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (f : ℕ → ℕ → ℝ) (hfc : ∀ i j : Fin n, f i j = c i j) (g : Equiv.Perm (Fin n)) (hg : IsCPlus g) :
    cycSum c g = ∑ i ∈ Finset.range (n - 1), f (1 + i - 2) (1 + i) + f (n - 2) (n - 1) := by
  classical
  let R : ℕ → ℕ → Prop := fun i j => j = i + 2 ∨ (i = 0 ∧ j = 1) ∨ (i = n - 2 ∧ j = n - 1)
  have hN : ∀ i j : Fin n, (if Neighbours g i j then c i j else 0) =
      (if R i j then f i j else 0) + if R j i then f j i else 0 := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [hfc, hfc, hc j i]
    rcases lt_trichotomy i j with h | h | h
    · have h' : (i : ℕ) < j := h
      have e1 : Neighbours g i j ↔ R i j := by
        rw [hg i j h]; simp only [R]; omega
      have e2 : ¬ R j i := by simp only [R]; omega
      simp [e1, e2]
    · subst h
      have e2 : ¬ R i i := by simp only [R]; omega
      simp [neighbours_irrefl hn, e2]
    · have h' : (j : ℕ) < i := h
      have e1 : Neighbours g i j ↔ R j i := by
        rw [neighbours_comm, hg j i h]; simp only [R]; omega
      have e2 : ¬ R i j := by simp only [R]; omega
      simp [e1, e2]
  have h2 := two_mul_cycSum hn c hc g
  simp only [hN, Finset.sum_add_distrib] at h2
  rw [Finset.sum_comm (f := fun i j : Fin n => if R j i then f j i else 0), ← two_mul] at h2
  have h3 := mul_left_cancel₀ (two_ne_zero) h2
  rw [h3, Finset.sum_comm]
  have inner : ∀ j : Fin n, ∑ i : Fin n, (if R i j then f i j else 0) =
      (if 2 ≤ (j : ℕ) then f (j - 2) j else 0) + (if (j : ℕ) = 1 then f 0 1 else 0) +
        if (j : ℕ) = n - 1 then f (n - 2) (n - 1) else 0 := by
    intro j
    have hj := j.isLt
    have split : ∀ i : Fin n, (if R i j then f i j else 0) =
        (if (i : ℕ) = j - 2 then (if 2 ≤ (j : ℕ) then f (j - 2) j else 0) else 0) +
        (if (i : ℕ) = 0 then (if (j : ℕ) = 1 then f 0 1 else 0) else 0) +
        if (i : ℕ) = n - 2 then (if (j : ℕ) = n - 1 then f (n - 2) (n - 1) else 0) else 0 := by
      intro i
      have hi := i.isLt
      by_cases a : (j : ℕ) = i + 2
      · have b : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) := by omega
        have d : ¬ ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) := by omega
        have a1 : (i : ℕ) = j - 2 := by omega
        have a2 : 2 ≤ (j : ℕ) := by omega
        rw [← ite_and, ← ite_and, ← ite_and, ite_eq_left (show R i j from Or.inl a), ite_eq_left ⟨a1, a2⟩,
          ite_eq_right b, ite_eq_right d, add_zero, add_zero, ← a1]
      · by_cases b : (i : ℕ) = 0 ∧ (j : ℕ) = 1
        · have d : ¬ ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) := by omega
          rw [← ite_and, ← ite_and, ← ite_and, ite_eq_left (show R i j from Or.inr (Or.inl b)),
            ite_eq_right (by omega), ite_eq_left b, ite_eq_right d, b.1, b.2]
          simp
        · by_cases d : (i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1
          · rw [← ite_and, ← ite_and, ← ite_and, ite_eq_left (show R i j from Or.inr (Or.inr d)),
              ite_eq_right (by omega), ite_eq_right b, ite_eq_left d, d.1, d.2]
            simp
          · rw [← ite_and, ← ite_and, ← ite_and,
              ite_eq_right (show ¬ R i j from fun h => h.elim a fun h => h.elim b d),
              ite_eq_right (by omega), ite_eq_right b, ite_eq_right d]
            simp
    simp only [split, Finset.sum_add_distrib]
    have pick : ∀ (m : ℕ) (hm : m < n) (z : ℝ), ∑ i : Fin n, (if (i : ℕ) = m then z else 0) = z := by
      intro m hm z
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right fun h => hb (Fin.ext h)]
      · simp
    rw [pick _ (by omega), pick _ (by omega), pick _ (by omega)]
  simp only [inner]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if 2 ≤ j then f (j - 2) j else 0) +
    (if j = 1 then f 0 1 else 0) + if j = n - 1 then f (n - 2) (n - 1) else 0) n,
    Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) (n - 1),
    ite_eq_left (Finset.mem_range.2 (by omega))]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [show ¬ 2 ≤ 0 by norm_num, show ¬ (0 = 1) by norm_num, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, add_comm 1 i]

theorem cycSum_le_of_greedy (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (h : ∀ a j x y : Fin n, (a : ℕ) = j - 2 → 1 ≤ (j : ℕ) → j < x → (j : ℕ) - 1 ≤ y →
      c a x + c j y ≤ c a j + c x y) (g g' : Equiv.Perm (Fin n)) (hg : IsCPlus g) :
    cycSum c g' ≤ cycSum c g := by
  let q : ℕ → Fin n := fun i => ⟨min i (n - 1), by omega⟩
  let f : ℕ → ℕ → ℝ := fun i j => c (q i) (q j)
  have hq : ∀ i : Fin n, q i = i := fun i => Fin.ext (by simp only [q]; have := i.isLt; omega)
  have hfc : ∀ i j : Fin n, f i j = c i j := fun i j => by simp only [f, hq]
  obtain ⟨w, hw, hs⟩ := cycSum_eq_path hn c f hfc g'
  rw [hs, cycSum_plus hn c hc f hfc g hg]
  refine path_le f (fun i j => hc _ _) n ?_ (n - 1) 1 w le_rfl (by omega) hw
  intro j x y hj hx hxn hy hyn
  apply h
  · simp only [q]; omega
  · simp only [q]; omega
  · show min j (n - 1) < min x (n - 1); omega
  · simp only [q]; omega

/-- Lemma 4.2, with the inequality assumed for equal indices too. -/
theorem sum_le_of_isCPlus (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (h : ∀ i i' j j', i ≤ i' → j ≤ j' → c i j' + c i' j ≤ c i j + c i' j')
    (g g' : Equiv.Perm (Fin n)) (hg : IsCPlus g) : cycSum c g' ≤ cycSum c g := by
  refine cycSum_le_of_greedy hn c hc ?_ g g' hg
  intro a j x y ha hj hx hy
  have := h a y j x (show (a : ℕ) ≤ y by omega) hx.le
  rw [hc j y, hc x y]
  linarith

/-- Lemma 4.1, with the inequality assumed for equal indices too. -/
theorem sum_le_of_isCMinus (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i)
    (h : ∀ i i' j j', i ≤ i' → j ≤ j' → c i j + c i' j' ≤ c i j' + c i' j)
    (g g' : Equiv.Perm (Fin n)) (hg : IsCMinus g) : cycSum c g' ≤ cycSum c g := by
  have h1 : cycSum c g = cycSum c ((plusPerm n).trans (minusPerm n)) :=
    cycSum_congr hn c hc _ _ (neighbours_congr hn fun i j hij => by
      rw [hg i j hij, isCMinus_minusPerm hn i j hij])
  rw [h1]
  let c' : Fin n → Fin n → ℝ := fun i j => c (minusPerm n i) (minusPerm n j)
  have h2 : cycSum c g' = cycSum c' (g'.trans (minusPerm n).symm) := by
    simp [cycSum, c']
  have h3 : cycSum c ((plusPerm n).trans (minusPerm n)) = cycSum c' (plusPerm n) := rfl
  rw [h2, h3]
  refine cycSum_le_of_greedy hn c' (fun i j => hc _ _) ?_ _ _ (isCPlus_plusPerm hn)
  intro a j x y ha hj hx hy
  have hjn := j.isLt
  have hxn := x.isLt
  have hyn := y.isLt
  have hx' : (j : ℕ) < x := hx
  simp only [c']
  by_cases hm : (j : ℕ) % 4 = 1 ∨ (j : ℕ) % 4 = 2
  · have h4 := h (minusPerm n a) (minusPerm n y) (minusPerm n x) (minusPerm n j)
      (by
        show minusFun n a ≤ minusFun n y
        rw [ha]; unfold minusFun; split_ifs <;> omega)
      (by
        show minusFun n x ≤ minusFun n j
        unfold minusFun; split_ifs <;> omega)
    rw [hc (minusPerm n j) (minusPerm n y), hc (minusPerm n x) (minusPerm n y)]
    linarith
  · have h4 := h (minusPerm n y) (minusPerm n a) (minusPerm n j) (minusPerm n x)
      (by
        show minusFun n y ≤ minusFun n a
        rw [ha]; unfold minusFun; split_ifs <;> omega)
      (by
        show minusFun n j ≤ minusFun n x
        unfold minusFun; split_ifs <;> omega)
    rw [hc (minusPerm n j) (minusPerm n y), hc (minusPerm n x) (minusPerm n y)]
    linarith

end Max

end SignDetDecidesCyclicOrderMaximizesSpectral
