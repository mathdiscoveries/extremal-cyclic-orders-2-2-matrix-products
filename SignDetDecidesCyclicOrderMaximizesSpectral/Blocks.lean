/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.List.Induction
public import Mathlib.GroupTheory.Perm.Sign
public import SignDetDecidesCyclicOrderMaximizesSpectral.PartB
public import SignDetDecidesCyclicOrderMaximizesSpectral.Rates

/-!
# Long words: grouping equal factors, and exchanging two letters

All matrices here are nonnegative with positive off-diagonal entries and a positive diagonal entry at one
fixed place. The file proves:

* `exists_grouped`: for a finite list `S` of indices there is a constant `C` such that the entries of every
  list `l` with members in `S` can be reordered so that the product of the matrices along the new list has
  both row sums within a factor `e^C` of the product of the spectral radii of the factors;
* `exists_swap_bound`: for a finite set of letters there is a constant `C` such that exchanging two letters
  of a word, of any length `L ≥ 1`, changes `ln ρ` of its product by at most `C`;
* `exists_between`: if a real function of words changes by at most `C ≥ 0` when two letters are exchanged,
  then every real number between its values at two orderings of a word is within `C` of its value at some
  ordering.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

/-! ### Row sums -/

/-- `X` is nonnegative and both of its row sums lie between `e^{x-C}` and `e^{x+C}`. -/
structure Near (X : Matrix (Fin 2) (Fin 2) ℝ) (x C : ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ X a b
  lower : ∀ a, Real.exp (x - C) ≤ X a 0 + X a 1
  upper : ∀ a, X a 0 + X a 1 ≤ Real.exp (x + C)

theorem Near.one : Near 1 0 0 := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> norm_num
  · fin_cases a <;> simp [Matrix.one_apply]
  · fin_cases a <;> simp [Matrix.one_apply]

theorem Near.mul {X Y : Matrix (Fin 2) (Fin 2) ℝ} {x y C D : ℝ} (hX : Near X x C) (hY : Near Y y D) :
    Near (X * Y) (x + y) (C + D) := by
  have e : ∀ a, (X * Y) a 0 + (X * Y) a 1 = X a 0 * (Y 0 0 + Y 0 1) + X a 1 * (Y 1 0 + Y 1 1) :=
    fun a => by rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hX.nonneg a c) (hY.nonneg c b)
  · rw [e, show x + y - (C + D) = (x - C) + (y - D) by ring, Real.exp_add]
    calc _ ≤ (X a 0 + X a 1) * Real.exp (y - D) :=
          mul_le_mul_of_nonneg_right (hX.lower a) (Real.exp_pos _).le
      _ = X a 0 * Real.exp (y - D) + X a 1 * Real.exp (y - D) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hY.lower 0) (hX.nonneg a 0))
          (mul_le_mul_of_nonneg_left (hY.lower 1) (hX.nonneg a 1))
  · rw [e, show x + y + (C + D) = (x + C) + (y + D) by ring, Real.exp_add]
    calc _ ≤ X a 0 * Real.exp (y + D) + X a 1 * Real.exp (y + D) :=
          add_le_add (mul_le_mul_of_nonneg_left (hY.upper 0) (hX.nonneg a 0))
            (mul_le_mul_of_nonneg_left (hY.upper 1) (hX.nonneg a 1))
      _ = (X a 0 + X a 1) * Real.exp (y + D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hX.upper a) (Real.exp_pos _).le

/-- The Collatz–Wielandt bounds for the vector `(1, 1)`. -/
theorem Near.log {i₀ : Fin 2} {X : Matrix (Fin 2) (Fin 2) ℝ} {x C : ℝ} (hX : Near X x C)
    (hty : Ty i₀ X) : |Real.log (specRadius X) - x| ≤ C := by
  obtain ⟨l, hl, h⟩ := exists_left X hty.nonneg hty.off01 hty.off10
  have hρ := hty.specRadius_pos
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hs : 0 < l 0 + l 1 := add_pos (hl 0) (hl 1)
  have e : specRadius X * (l 0 + l 1) = l 0 * (X 0 0 + X 0 1) + l 1 * (X 1 0 + X 1 1) := by
    linear_combination -h0 - h1
  have lo : Real.exp (x - C) ≤ specRadius X := by
    refine le_of_mul_le_mul_right ?_ hs
    rw [e]
    have := mul_le_mul_of_nonneg_left (hX.lower 0) (hl 0).le
    have := mul_le_mul_of_nonneg_left (hX.lower 1) (hl 1).le
    linarith
  have up : specRadius X ≤ Real.exp (x + C) := by
    refine le_of_mul_le_mul_right ?_ hs
    rw [e]
    have := mul_le_mul_of_nonneg_left (hX.upper 0) (hl 0).le
    have := mul_le_mul_of_nonneg_left (hX.upper 1) (hl 1).le
    linarith
  rw [abs_le]
  constructor
  · linarith [(Real.le_log_iff_exp_le hρ).2 lo]
  · linarith [(Real.log_le_iff_le_exp hρ).2 up]

/-- The powers of one factor, with a constant that does not depend on the exponent. -/
theorem exists_near_pow {i₀ : Fin 2} {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : Ty i₀ A) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℕ, Near (A ^ r) (r * Real.log (specRadius A)) C := by
  obtain ⟨u, hu, h⟩ := exists_right A hA.nonneg hA.off01 hA.off10
  have hρ := hA.specRadius_pos
  have hpow : ∀ r : ℕ, A ^ r *ᵥ u = specRadius A ^ r • u := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hnn : ∀ r : ℕ, ∀ a b, 0 ≤ (A ^ r) a b := by
    intro r
    induction r with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ r ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hA.nonneg c b)
  set C := |Real.log (u 0) - Real.log (u 1)|
  have hcmp : ∀ a b, u b ≤ Real.exp C * u a := by
    intro a b
    have : Real.log (u b) ≤ C + Real.log (u a) := by
      have h1 := le_abs_self (Real.log (u 0) - Real.log (u 1))
      have h2 := neg_abs_le (Real.log (u 0) - Real.log (u 1))
      have h3 := abs_nonneg (Real.log (u 0) - Real.log (u 1))
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, C] <;> linarith
    calc u b = Real.exp (Real.log (u b)) := (Real.exp_log (hu b)).symm
      _ ≤ Real.exp (C + Real.log (u a)) := Real.exp_le_exp.2 this
      _ = _ := by rw [Real.exp_add, Real.exp_log (hu a)]
  have hexp : ∀ r : ℕ, Real.exp (r * Real.log (specRadius A)) = specRadius A ^ r := fun r => by
    rw [mul_comm, Real.exp_mul, Real.exp_log hρ, Real.rpow_natCast]
  refine ⟨C, abs_nonneg _, fun r => ⟨hnn r, fun a => ?_, fun a => ?_⟩⟩
  · have hr := congrFun (hpow r) a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr
    rw [Real.exp_sub, hexp, div_le_iff₀ (Real.exp_pos _)]
    refine le_of_mul_le_mul_right ?_ (hu a)
    rw [← hr]
    have h1 := mul_le_mul_of_nonneg_left (hcmp a 0) (hnn r a 0)
    have h2 := mul_le_mul_of_nonneg_left (hcmp a 1) (hnn r a 1)
    linarith
  · have hr := congrFun (hpow r) a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr
    rw [Real.exp_add, hexp]
    refine le_of_mul_le_mul_right ?_ (hu a)
    have h1 := mul_le_mul_of_nonneg_left (hcmp 0 a) (hnn r a 0)
    have h2 := mul_le_mul_of_nonneg_left (hcmp 1 a) (hnn r a 1)
    calc _ = (A ^ r) a 0 * u a + (A ^ r) a 1 * u a := by ring
      _ ≤ (A ^ r) a 0 * (Real.exp C * u 0) + (A ^ r) a 1 * (Real.exp C * u 1) := add_le_add h1 h2
      _ = ((A ^ r) a 0 * u 0 + (A ^ r) a 1 * u 1) * Real.exp C := by ring
      _ = _ := by rw [hr]; ring

/-- The word that collects equal factors in blocks. It takes the place of Lemma 7.7. -/
theorem exists_grouped {α : Type} {i₀ : Fin 2} (Φ : α → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : ∀ x, Ty i₀ (Φ x)) (S : List α) : ∃ C, 0 ≤ C ∧ ∀ l : List α, (∀ x ∈ l, x ∈ S) →
      ∃ l' : List α, l'.Perm l ∧ Near (l'.map Φ).reverse.prod
        (l.map fun x => Real.log (specRadius (Φ x))).sum C := by
  classical
  induction S with
  | nil =>
    refine ⟨0, le_rfl, fun l hl => ⟨[], ?_⟩⟩
    have h0 : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using hl x hx
    subst h0
    exact ⟨List.Perm.refl _, by simpa using Near.one⟩
  | cons s S ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, hpow⟩ := exists_near_pow (hΦ s)
    refine ⟨D + C, add_nonneg hD hC, fun l hl => ?_⟩
    have hperm := List.filter_append_perm (fun x => decide (x = s)) l
    set l₁ := l.filter fun x => decide (x = s)
    set l₂ := l.filter fun x => !decide (x = s)
    have h1 : l₁ = List.replicate l₁.length s := List.eq_replicate_of_mem fun x hx => by
      simpa using (List.mem_filter.1 hx).2
    obtain ⟨l₂', hp, hn⟩ := h l₂ (by
      intro x hx
      have hx := List.mem_filter.1 hx
      have h3 := hl x hx.1
      have h4 : x ≠ s := by simpa using hx.2
      simpa [h4] using h3)
    refine ⟨l₂' ++ l₁, ?_, ?_⟩
    · exact (hp.append_right l₁).trans (List.perm_append_comm.trans hperm)
    · have h5 := (hpow l₁.length).mul hn
      have h6 : (l.map fun x => Real.log (specRadius (Φ x))).sum =
          l₁.length * Real.log (specRadius (Φ s)) +
            (l₂.map fun x => Real.log (specRadius (Φ x))).sum := by
        rw [← (hperm.map _).sum_eq, List.map_append, List.sum_append]
        congr 1
        rw [h1]
        simp
      have h7 : ((l₂' ++ l₁).map Φ).reverse.prod = Φ s ^ l₁.length * (l₂'.map Φ).reverse.prod := by
        rw [List.map_append, List.reverse_append, List.prod_append]
        congr 1
        rw [h1]
        simp
      rw [h6, h7]
      exact h5

/-! ### Splitting a list into opposite pairs -/

theorem exists_pairs {α : Type} (l : List α) : ∃ (pr : List (α × α)) (rest : List α),
    rest.length ≤ 1 ∧ ((pr.flatMap fun p => [p.1, p.2]) ++ rest).Perm l ∧
      ∀ H : α → α → ℝ, (∀ x y, H x y = H y x) →
        (List.zipWith H l l.reverse).sum =
          2 * (pr.map fun p => H p.1 p.2).sum + (rest.map fun x => H x x).sum := by
  induction l using List.bidirectionalRec with
  | nil => exact ⟨[], [], by simp, by simp, by simp⟩
  | singleton a => exact ⟨[], [a], by simp, by simp, by simp⟩
  | cons_append x m y ih =>
    obtain ⟨pr, rest, h1, h2, h3⟩ := ih
    refine ⟨(x, y) :: pr, rest, h1, ?_, fun H hH => ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      refine List.Perm.cons x ?_
      exact (h2.cons y).trans (List.perm_append_singleton y m).symm
    · have h4 := h3 H hH
      have h5 : List.zipWith H (x :: (m ++ [y])) (x :: (m ++ [y])).reverse =
          H x y :: (List.zipWith H m m.reverse ++ [H y x]) := by
        rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append, List.zipWith_cons_cons, List.zipWith_append (by simp)]
        rfl
      rw [h5, List.sum_cons, List.sum_append, h4, hH y x]
      simp
      ring

/-! ### Orderings of a word -/

theorem count_ofFn {α : Type} [DecidableEq α] {L : ℕ} (w : Fin L → α) (a : α) :
    (List.ofFn w).count a = (Finset.univ.filter fun i => w i = a).card := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  simp only [eq_comm (a := a)]
  rfl

theorem exists_perm_of_card {α : Type} [DecidableEq α] {L : ℕ} (w w' : Fin L → α)
    (h : ∀ a, (Finset.univ.filter fun i => w' i = a).card = (Finset.univ.filter fun i => w i = a).card) :
    ∃ σ : Equiv.Perm (Fin L), w' = w ∘ σ := by
  have e : ∀ a, Nonempty ({i // w' i = a} ≃ {i // w i = a}) := fun a => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact h a
  refine ⟨Equiv.ofFiberEquiv fun a => (e a).some, ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map (fun a => (e a).some) i).symm

theorem exists_perm_of_list {α : Type} {L : ℕ} (w : Fin L → α) (l : List α)
    (h : l.Perm (List.ofFn w)) : ∃ σ : Equiv.Perm (Fin L), List.ofFn (w ∘ σ) = l := by
  classical
  have hlen : l.length = L := by simpa using h.length_eq
  subst hlen
  obtain ⟨σ, hσ⟩ := exists_perm_of_card w l.get fun a => by
    have h2 : (List.ofFn l.get).count a = (List.ofFn w).count a := by
      rw [List.ofFn_get]; exact h.count_eq a
    rw [count_ofFn, count_ofFn] at h2
    convert h2
  exact ⟨σ, by rw [← hσ, List.ofFn_get]⟩

theorem wordMatrix_eq_map (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) :
    wordMatrix M w = ((List.ofFn w).map fun k => letterMatrix k * M).reverse.prod := by
  rw [wordMatrix, List.map_ofFn]; rfl

/-! ### Exchanging two letters -/

/-- The spectral radius is monotone in the entries, up to a factor. -/
theorem specRadius_le_mul {i₀ : Fin 2} {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : Ty i₀ X) (hY : Ty i₀ Y)
    {c : ℝ} (h : ∀ a b, X a b ≤ c * Y a b) : specRadius X ≤ c * specRadius Y := by
  obtain ⟨u, hu, hue⟩ := exists_right X hX.nonneg hX.off01 hX.off10
  obtain ⟨l, hl, hle⟩ := exists_left Y hY.nonneg hY.off01 hY.off10
  have u0 := congrFun hue 0
  have u1 := congrFun hue 1
  have l0 := congrFun hle 0
  have l1 := congrFun hle 1
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at u0 u1 l0 l1
  have hs : 0 < l 0 * u 0 + l 1 * u 1 := add_pos (mul_pos (hl 0) (hu 0)) (mul_pos (hl 1) (hu 1))
  refine le_of_mul_le_mul_right ?_ hs
  have t := fun a b => mul_le_mul_of_nonneg_left (h a b) (mul_pos (hl a) (hu b)).le
  have e1 : specRadius X * (l 0 * u 0 + l 1 * u 1) = l 0 * u 0 * X 0 0 + l 0 * u 1 * X 0 1 +
      l 1 * u 0 * X 1 0 + l 1 * u 1 * X 1 1 := by
    linear_combination (-l 0) * u0 - l 1 * u1
  have e2 : c * specRadius Y * (l 0 * u 0 + l 1 * u 1) = l 0 * u 0 * (c * Y 0 0) +
      l 0 * u 1 * (c * Y 0 1) + l 1 * u 0 * (c * Y 1 0) + l 1 * u 1 * (c * Y 1 1) := by
    linear_combination (-c * u 0) * l0 - (c * u 1) * l1
  rw [e1, e2]
  linarith [t 0 0, t 0 1, t 1 0, t 1 1]

theorem ofFn_prod_le : ∀ (n : ℕ) (A B : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin n → ℝ),
    (∀ i a b, 0 ≤ A i a b) → (∀ i a b, 0 ≤ B i a b) → (∀ i, 0 ≤ c i) →
    (∀ i a b, A i a b ≤ c i * B i a b) →
    ∀ a b, (List.ofFn A).prod a b ≤ (∏ i, c i) * (List.ofFn B).prod a b := by
  intro n
  induction n with
  | zero => intro A B c _ _ _ _ a b; simp
  | succ n ih =>
    intro A B c hA hB hc h a b
    have h1 := ih (fun i => A i.succ) (fun i => B i.succ) (fun i => c i.succ) (fun i => hA _)
      (fun i => hB _) (fun i => hc _) fun i => h _
    have hnn := list_prod_nonneg (List.ofFn fun i : Fin n => A i.succ) (by
      intro X hX
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
      exact hA _)
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    calc _ ≤ (c 0 * B 0 a d) * ((∏ i : Fin n, c i.succ) * (List.ofFn fun i : Fin n => B i.succ).prod d b) :=
          mul_le_mul (h 0 a d) (h1 d b) (hnn d b) (mul_nonneg (hc 0) (hB 0 a d))
      _ = _ := by ring

theorem exists_letter_bound {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ a b, 0 ≤ M a b)
    (K : Finset (ℕ × ℕ)) : ∃ B : ℝ, 1 ≤ B ∧ ∀ k ∈ K, ∀ l ∈ K, ∀ a b,
      (letterMatrix k * M) a b ≤ B * (letterMatrix l * M) a b := by
  let m := K.sup fun l => max l.1 l.2
  refine ⟨2 ^ m, one_le_pow₀ (by norm_num), fun k _ l hl a b => ?_⟩
  have hm : max l.1 l.2 ≤ m := Finset.le_sup (f := fun l : ℕ × ℕ => max l.1 l.2) hl
  have key : ∀ x y : ℕ, y ≤ m → ((1 : ℝ) / 2) ^ x ≤ 2 ^ m * (1 / 2) ^ y := by
    intro x y hy
    have h1 : ((1 : ℝ) / 2) ^ x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ m * (1 / 2) ^ y := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hy
    linarith
  fin_cases a
  · simp only [Fin.zero_eta, letterMatrix, diagMat_mul_zero]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (key _ _ (by omega)) (hM _ _)
  · simp only [Fin.mk_one, letterMatrix, diagMat_mul_one]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (key _ _ (by omega)) (hM _ _)

theorem exists_swap_bound {i₀ : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i₀ M)
    (K : Finset (ℕ × ℕ)) : ∃ C, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (w : Fin L → ℕ × ℕ), (∀ i, w i ∈ K) →
      ∀ i j, |Real.log (specRadius (wordMatrix M (w ∘ Equiv.swap i j))) -
        Real.log (specRadius (wordMatrix M w))| ≤ C := by
  obtain ⟨B, hB, h⟩ := exists_letter_bound hM.nonneg K
  have hB0 : 0 < B := by linarith
  have one_side : ∀ (L : ℕ) [NeZero L] (w w' : Fin L → ℕ × ℕ), (∀ i, w i ∈ K) → (∀ i, w' i ∈ K) →
      ∀ i j, (∀ k, k ≠ i → k ≠ j → w' k = w k) →
      Real.log (specRadius (wordMatrix M w')) ≤
        2 * Real.log B + Real.log (specRadius (wordMatrix M w)) := by
    intro L _ w w' hw hw' i j hij
    have t := wordMatrix_ty hM w
    have t' := wordMatrix_ty hM w'
    let c : Fin L → ℝ := fun k => if w' k = w k then 1 else B
    have hc : ∀ k, 0 ≤ c k := fun k => by simp only [c]; split_ifs <;> linarith
    have hprod : ∏ k, c (Fin.rev k) ≤ B ^ 2 := by
      rw [show ∏ k, c (Fin.rev k) = ∏ k, c k from Equiv.prod_comp Fin.revPerm c]
      simp only [c]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      apply pow_le_pow_right₀ hB
      refine le_trans (Finset.card_le_card (t := {i, j}) fun k hk => ?_) Finset.card_le_two
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      exact hk (hij k hc.1 hc.2)
    have hle : ∀ a b, wordMatrix M w' a b ≤ B ^ 2 * wordMatrix M w a b := by
      intro a b
      have h1 := ofFn_prod_le L (fun k => letterMatrix (w' (Fin.rev k)) * M)
        (fun k => letterMatrix (w (Fin.rev k)) * M) (fun k => c (Fin.rev k))
        (fun k => (letterMatrix_mul_ty hM _).nonneg) (fun k => (letterMatrix_mul_ty hM _).nonneg)
        (fun k => hc _) (fun k a b => by
          simp only [c]
          split_ifs with he
          · rw [he, one_mul]
          · exact h _ (hw' _) _ (hw _) a b) a b
      rw [← wordMatrix_eq_rev, ← wordMatrix_eq_rev] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hprod (t.nonneg a b))
    have h2 := specRadius_le_mul t' t hle
    have h3 := Real.log_le_log t'.specRadius_pos h2
    rw [Real.log_mul (by positivity) t.specRadius_pos.ne', Real.log_pow] at h3
    exact_mod_cast h3
  refine ⟨2 * Real.log B, mul_nonneg (by norm_num) (Real.log_nonneg hB), fun L _ w hw i j => ?_⟩
  have hs : ∀ k, k ≠ i → k ≠ j → (w ∘ Equiv.swap i j) k = w k := fun k h1 h2 => by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h1 := one_side L w (w ∘ Equiv.swap i j) hw (fun k => hw _) i j hs
  have h2 := one_side L (w ∘ Equiv.swap i j) w (fun k => hw _) hw i j fun k a b => (hs k a b).symm
  rw [abs_le]
  constructor <;> linarith

/-- A discrete intermediate value theorem along a product of transpositions. It replaces the words of
Section 7.4 that mix constant blocks with alternating blocks. -/
theorem exists_between {L : ℕ} {K : Finset (ℕ × ℕ)} (r : (Fin L → ℕ × ℕ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : Fin L → ℕ × ℕ, (∀ i, w i ∈ K) → ∀ i j, |r (w ∘ Equiv.swap i j) - r w| ≤ C)
    (σ : Equiv.Perm (Fin L)) : ∀ w : Fin L → ℕ × ℕ, (∀ i, w i ∈ K) → ∀ x, r w ≤ x → x ≤ r (w ∘ σ) →
      ∃ τ : Equiv.Perm (Fin L), |r (w ∘ τ) - x| ≤ C := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    intro w _ x h1 h2
    refine ⟨1, ?_⟩
    have h2 : x ≤ r w := h2
    show |r w - x| ≤ C
    rw [abs_le]
    constructor <;> linarith
  | swap_mul f i j _ ih =>
    intro w hw x h1 h2
    have h3 := abs_le.1 (h w hw i j)
    rcases le_total x (r (w ∘ Equiv.swap i j)) with h4 | h4
    · refine ⟨1, ?_⟩
      show |r w - x| ≤ C
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨τ, hτ⟩ := ih (w ∘ Equiv.swap i j) (fun k => hw _) x h4 h2
      exact ⟨Equiv.swap i j * τ, hτ⟩

end SignDetDecidesCyclicOrderMaximizesSpectral
