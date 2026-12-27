/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import SignDetDecidesCyclicOrderMaximizesSpectral.Cycles
public import SignDetDecidesCyclicOrderMaximizesSpectral.OneLetter

/-!
# Closed laps

For a family (B1) or (B2) with the hypotheses `IsValid`, this file links the lap equations with the maps
that divide out powers of `2`, shows that the word of a lap with odd multiplier `N` consists of letters,
and proves the integer half of the criterion of Part B:

* `exists_odd_solution`: for every word of `L ≥ 1` letters there are an odd `N` and a closed sequence of
  real states for the base offsets multiplied by `N`, such that the word is the halving word of a closed lap
  for `N` if all these states are positive;
* `specRadius_word_ne_one`: `ρ(P(w)) ≠ 1` for every word `w` of `L ≥ 1` letters;
* `realizable_iff`: such a word is realizable if and only if `ρ(P(w)) < 1`.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Matrix

/-! ### Odd parts -/

/-- The uniqueness of the factorisation `N = 2^w x` with `x` odd. -/
theorem two_pow_mul_eq_iff {w x N : ℕ} (hx : Odd x) (hN : 0 < N) :
    2 ^ w * x = N ↔ x = oddPart N ∧ w = padicValNat 2 N := by
  have hdvd : 2 ^ padicValNat 2 N ∣ N := pow_padicValNat_dvd
  constructor
  · rintro rfl
    have h2 : ¬ 2 ∣ x := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at h2
    have hv : padicValNat 2 (2 ^ w * x) = w := by
      rw [padicValNat.mul (by positivity) hx0, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd h2, add_zero]
    refine ⟨?_, hv.symm⟩
    rw [oddPart, hv, Nat.mul_div_cancel_left _ (by positivity)]
  · rintro ⟨rfl, rfl⟩
    exact Nat.mul_div_cancel' hdvd

theorem coupled_lap_iff (a b e d c f : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (L : ℕ) [NeZero L]
    (x y : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (w : Fin L → ℕ × ℕ) :
    (∀ i, 2 ^ (w i).1 * x (i + 1) = a * x i + b * y i + c ∧
        2 ^ (w i).2 * y (i + 1) = e * x i + d * y i + f) ↔
      ∀ i, (x (i + 1) = oddPart (a * x i + b * y i + c) ∧
          y (i + 1) = oddPart (e * x i + d * y i + f)) ∧
        (w i).1 = padicValNat 2 (a * x i + b * y i + c) ∧
        (w i).2 = padicValNat 2 (e * x i + d * y i + f) := by
  refine forall_congr' fun i => ?_
  have h1 := Nat.mul_pos hb (hy i).pos
  have h2 := Nat.mul_pos he (hx i).pos
  rw [two_pow_mul_eq_iff (hx (i + 1)) (by omega), two_pow_mul_eq_iff (hy (i + 1)) (by omega)]
  tauto

theorem recurrence_lap_iff (a b c : ℕ) (ha : 1 ≤ a) (L : ℕ) [NeZero L]
    (x : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (w : Fin L → ℕ) :
    (∀ i, 2 ^ w i * x (i + 1) = a * x i + b * x (i - 1) + c) ↔
      IsCycle a b c x ∧ ∀ i, w i = padicValNat 2 (a * x i + b * x (i - 1) + c) := by
  rw [IsCycle, ← forall_and]
  refine forall_congr' fun i => ?_
  have h1 := Nat.mul_pos ha (hx i).pos
  rw [two_pow_mul_eq_iff (hx (i + 1)) (by omega)]
  have := hx i
  tauto

theorem lap_letters (F : HalvingFamily) (hF : F.IsValid) (N : ℕ) (hN : Odd N) (L : ℕ) [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : F.IsLapWord N w) : ∀ i, F.IsLetter (w i) := by
  have hexp : ∀ {w x : ℕ}, Even (2 ^ w * x) → Odd x → 1 ≤ w := by
    intro w x h hx
    by_contra hc
    have : w = 0 := by omega
    subst this
    rw [pow_zero, one_mul] at h
    exact Nat.not_even_iff_odd.2 hx h
  cases F with
  | coupled a b e d c₀ f₀ =>
    obtain ⟨-, -, -, -, -, hc, hf⟩ := hF
    obtain ⟨x, y, hxy, h⟩ := hw
    intro i
    have par : ∀ {a b c₀ x y : ℕ}, Odd x → Odd y → c₀ ≡ a + b [MOD 2] →
        Even (a * x + b * y + N * c₀) := by
      intro a b c₀ x y hx hy hc
      have h1 : Even (a + b) ↔ Even c₀ := by rw [Nat.even_iff, Nat.even_iff, hc]
      simp only [Nat.even_add, Nat.even_mul, Nat.not_even_iff_odd.2 hx, Nat.not_even_iff_odd.2 hy,
        Nat.not_even_iff_odd.2 hN, or_false, false_or] at h1 ⊢
      exact h1
    exact ⟨hexp (by rw [(h i).1]; exact par (hxy i).1 (hxy i).2 hc) (hxy (i + 1)).1,
      hexp (by rw [(h i).2]; exact par (hxy i).1 (hxy i).2 hf) (hxy (i + 1)).2⟩
  | recurrence a b =>
    obtain ⟨-, -, hab⟩ := hF
    obtain ⟨x, hx, h⟩ := hw
    intro i
    refine ⟨hexp ?_ (hx (i + 1)), (h i).1⟩
    rw [(h i).2]
    have h1 : ¬ Even (a + b) := Nat.not_even_iff_odd.2 hab
    simp only [Nat.even_add, Nat.even_mul, Nat.not_even_iff_odd.2 (hx i),
      Nat.not_even_iff_odd.2 (hx (i - 1)), Nat.not_even_iff_odd.2 hN, or_false] at h1 ⊢
    tauto

/-! ### Integer solutions -/

/-- The general statement on square integer systems behind Lemma 6.2, by Cramer's rule. -/
theorem exists_odd_multiple {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hinj : ∀ V, (∀ i, (2 : ℤ) ∣ f V i) → ∀ i, (2 : ℤ) ∣ V i) (κ : ι → ℤ)
    (hκ : ∀ i, (2 : ℤ) ∣ f 1 i - κ i) :
    ∃ N : ℕ, Odd N ∧ ∃ X : ι → ℤ, f X = (N : ℤ) • κ ∧ ∀ i, Odd (X i) := by
  set A := LinearMap.toMatrix' f with hA
  have hAv : ∀ v, A *ᵥ v = f v := fun v => LinearMap.toMatrix'_mulVec f v
  have hdet : Odd A.det := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h
    have h0 : (A.map (Int.castRingHom (ZMod 2))).det = 0 := by
      have h1 := RingHom.map_det (Int.castRingHom (ZMod 2)) A
      rw [RingHom.mapMatrix_apply] at h1
      rw [← h1]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast h)
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    let V : ι → ℤ := fun i => ((v i).val : ℤ)
    have hV : (fun i => (Int.castRingHom (ZMod 2)) (V i)) = v := by
      funext i; simp [V]
    have hdiv : ∀ i, (2 : ℤ) ∣ f V i := by
      intro i
      have h1 := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) A V i
      rw [hAv, show (Int.castRingHom (ZMod 2)) ∘ V = v from hV, hv0, Pi.zero_apply] at h1
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
    funext i
    have h2 := hinj V hdiv i
    have h3 : (Int.castRingHom (ZMod 2)) (V i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast h2)
    rw [Pi.zero_apply, ← hV]
    exact h3
  have hodd : Odd A.det.natAbs := Int.natAbs_odd.2 hdet
  obtain ⟨X, hX⟩ : ∃ X : ι → ℤ, f X = ((A.det.natAbs : ℕ) : ℤ) • κ := by
    refine ⟨A.det.sign • (A.adjugate *ᵥ κ), ?_⟩
    rw [map_smul, ← hAv, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, Int.sign_mul_self_eq_natAbs]
  refine ⟨_, hodd, X, hX, ?_⟩
  have h2 : ∀ i, (2 : ℤ) ∣ (X - 1) i := by
    apply hinj
    intro i
    rw [map_sub, hX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨k, hk⟩ := hκ i
    exact ⟨m * κ i - k, by rw [hm]; push_cast; linear_combination -hk⟩
  intro i
  obtain ⟨k, hk⟩ := h2 i
  exact ⟨k, by simp only [Pi.sub_apply, Pi.one_apply] at hk; linarith⟩

/-- The base offsets as a vector `κ`. -/
def HalvingFamily.base : HalvingFamily → Fin 2 → ℝ
  | .coupled _ _ _ _ c₀ f₀ => ![(c₀ : ℝ), (f₀ : ℝ)]
  | .recurrence _ _ => ![1, 0]

theorem HalvingFamily.IsValid.exists_ty {F : HalvingFamily} (hF : F.IsValid) :
    ∃ i, Ty i F.matrix := by
  cases F with
  | coupled a b e d c₀ f₀ =>
    obtain ⟨hb, he, had, -⟩ := hF
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hnn : ∀ i j, 0 ≤ (HalvingFamily.coupled a b e d c₀ f₀).matrix i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [HalvingFamily.matrix]
    rcases had with h | h
    · exact ⟨0, hnn, by simpa [HalvingFamily.matrix] using hb', by simpa [HalvingFamily.matrix] using he',
        by simpa [HalvingFamily.matrix] using Nat.pos_of_ne_zero h⟩
    · exact ⟨1, hnn, by simpa [HalvingFamily.matrix] using hb', by simpa [HalvingFamily.matrix] using he',
        by simpa [HalvingFamily.matrix] using Nat.pos_of_ne_zero h⟩
  | recurrence a b =>
    obtain ⟨ha, hb, -⟩ := hF
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    refine ⟨0, ?_, by simpa [HalvingFamily.matrix] using hb', by simp [HalvingFamily.matrix],
      by simpa [HalvingFamily.matrix] using ha'⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [HalvingFamily.matrix]

theorem HalvingFamily.IsValid.base_nonneg {F : HalvingFamily} (hF : F.IsValid) :
    (∀ i, 0 ≤ F.base i) ∧ ∃ i, 0 < F.base i := by
  cases F with
  | coupled a b e d c₀ f₀ =>
    obtain ⟨-, -, -, -, h, -⟩ := hF
    refine ⟨by intro i; fin_cases i <;> simp [HalvingFamily.base], ?_⟩
    rcases h with h | h
    · exact ⟨0, by simpa [HalvingFamily.base] using Nat.pos_of_ne_zero h⟩
    · exact ⟨1, by simpa [HalvingFamily.base] using Nat.pos_of_ne_zero h⟩
  | recurrence a b =>
    exact ⟨by intro i; fin_cases i <;> simp [HalvingFamily.base], 0, by simp [HalvingFamily.base]⟩

/-- One step of the state form of Lemma 6.1: `z' = D (M z + κ)`. -/
def IsStep (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : Fin 2 → ℝ) (l : ℕ × ℕ) (z z' : Fin 2 → ℝ) : Prop :=
  z' = letterMatrix l *ᵥ (M *ᵥ z + κ)

theorem isStep_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : Fin 2 → ℝ) (l : ℕ × ℕ) (z z' : Fin 2 → ℝ) :
    IsStep M κ l z z' ↔ 2 ^ l.1 * z' 0 = M 0 0 * z 0 + M 0 1 * z 1 + κ 0 ∧
      2 ^ l.2 * z' 1 = M 1 0 * z 0 + M 1 1 * z 1 + κ 1 := by
  have h : ∀ (k : ℕ) (x y : ℝ), x = (1 / 2) ^ k * y ↔ 2 ^ k * x = y := fun k x y => by
    have : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [one_div, inv_pow]
    constructor
    · rintro rfl; field_simp
    · rintro rfl; field_simp
  rw [IsStep, funext_iff, Fin.forall_fin_two, ← h, ← h]
  simp [letterMatrix, diagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Lemma 6.1, from laps to states. -/
theorem IsLapWord.states {F : HalvingFamily} {N L : ℕ} [NeZero L] {w : Fin L → ℕ × ℕ}
    (h : F.IsLapWord N w) : ∃ z : Fin L → Fin 2 → ℝ, (∀ i a, 0 < z i a) ∧
      ∀ i, IsStep F.matrix ((N : ℝ) • F.base) (w i) (z i) (z (i + 1)) := by
  cases F with
  | coupled a b e d c₀ f₀ =>
    obtain ⟨x, y, hxy, h⟩ := h
    refine ⟨fun i => ![(x i : ℝ), (y i : ℝ)], ?_, ?_⟩
    · intro i a
      have h1 := (hxy i).1.pos
      have h2 := (hxy i).2.pos
      fin_cases a <;> simpa
    · intro i
      rw [isStep_iff]
      have h1 := congrArg (Nat.cast (R := ℝ)) (h i).1
      have h2 := congrArg (Nat.cast (R := ℝ)) (h i).2
      push_cast at h1 h2
      simpa [HalvingFamily.matrix, HalvingFamily.base] using ⟨h1, h2⟩
  | recurrence a b =>
    obtain ⟨x, hx, h⟩ := h
    refine ⟨fun i => ![(x i : ℝ), (x (i - 1) : ℝ)], ?_, ?_⟩
    · intro i a
      have h1 := (hx i).pos
      have h2 := (hx (i - 1)).pos
      fin_cases a <;> simpa
    · intro i
      rw [isStep_iff]
      have h1 := congrArg (Nat.cast (R := ℝ)) (h i).2
      push_cast at h1
      simpa [HalvingFamily.matrix, HalvingFamily.base, (h i).1] using h1

/-- The form of Lemma 6.2 that is used, with the way back from states to laps. -/
theorem exists_odd_solution {F : HalvingFamily} (hF : F.IsValid) {L : ℕ} [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : ∀ i, F.IsLetter (w i)) : ∃ N : ℕ, Odd N ∧
      ∃ z : Fin L → Fin 2 → ℝ, (∀ i, IsStep F.matrix ((N : ℝ) • F.base) (w i) (z i) (z (i + 1))) ∧
        ((∀ i a, 0 < z i a) → F.IsLapWord N w) := by
  have two_dvd_pow : ∀ {k : ℕ}, 1 ≤ k → (2 : ℤ) ∣ 2 ^ k := fun hk => dvd_pow_self 2 (by omega)
  cases F with
  | coupled a b e d c₀ f₀ =>
    obtain ⟨-, -, -, hdet, -, hc, hf⟩ := hF
    let f : (Fin L × Fin 2 → ℤ) →ₗ[ℤ] (Fin L × Fin 2 → ℤ) :=
      { toFun := fun X p => if p.2 = 0
          then 2 ^ (w p.1).1 * X (p.1 + 1, 0) - (a * X (p.1, 0) + b * X (p.1, 1))
          else 2 ^ (w p.1).2 * X (p.1 + 1, 1) - (e * X (p.1, 0) + d * X (p.1, 1))
        map_add' := fun X Y => by
          funext p; simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun r X => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    have f0 : ∀ X i, f X (i, 0) = 2 ^ (w i).1 * X (i + 1, 0) - (a * X (i, 0) + b * X (i, 1)) :=
      fun X i => by simp [f]
    have f1 : ∀ X i, f X (i, 1) = 2 ^ (w i).2 * X (i + 1, 1) - (e * X (i, 0) + d * X (i, 1)) :=
      fun X i => by simp [f]
    let κ : Fin L × Fin 2 → ℤ := fun p => if p.2 = 0 then c₀ else f₀
    obtain ⟨N, hN, X, hX, hodd⟩ := exists_odd_multiple f (by
      intro V hV
      have key : ∀ i, (2 : ℤ) ∣ V (i, 0) ∧ (2 : ℤ) ∣ V (i, 1) := by
        intro i
        have h0 := hV (i, 0)
        have h1 := hV (i, 1)
        rw [f0, dvd_sub_right ((two_dvd_pow (hw i).1).mul_right _)] at h0
        rw [f1, dvd_sub_right ((two_dvd_pow (hw i).2).mul_right _)] at h1
        have hcop : IsCoprime (2 : ℤ) ((a : ℤ) * d - b * e) := by
          obtain ⟨k, hk⟩ := hdet
          exact ⟨-k, 1, by rw [hk]; ring⟩
        constructor
        · apply hcop.dvd_of_dvd_mul_left
          have := dvd_sub (h0.mul_left (d : ℤ)) (h1.mul_left (b : ℤ))
          rwa [show (d : ℤ) * (a * V (i, 0) + b * V (i, 1)) - b * (e * V (i, 0) + d * V (i, 1)) =
            (a * d - b * e) * V (i, 0) by ring] at this
        · apply hcop.dvd_of_dvd_mul_left
          have := dvd_sub (h1.mul_left (a : ℤ)) (h0.mul_left (e : ℤ))
          rwa [show (a : ℤ) * (e * V (i, 0) + d * V (i, 1)) - e * (a * V (i, 0) + b * V (i, 1)) =
            (a * d - b * e) * V (i, 1) by ring] at this
      rintro ⟨i, j⟩
      fin_cases j
      · exact (key i).1
      · exact (key i).2) κ (by
      have hc' : (2 : ℤ) ∣ a + b - c₀ := by
        have := (Nat.modEq_iff_dvd.1 hc); push_cast at this; exact this
      have hf' : (2 : ℤ) ∣ e + d - f₀ := by
        have := (Nat.modEq_iff_dvd.1 hf); push_cast at this; exact this
      rintro ⟨i, j⟩
      fin_cases j
      · show (2 : ℤ) ∣ f 1 (i, 0) - c₀
        rw [f0]
        simp only [Pi.one_apply, mul_one]
        obtain ⟨k, hk⟩ := two_dvd_pow (hw i).1
        obtain ⟨m, hm⟩ := hc'
        exact ⟨k - m - c₀, by rw [hk]; linear_combination -hm⟩
      · show (2 : ℤ) ∣ f 1 (i, 1) - f₀
        rw [f1]
        simp only [Pi.one_apply, mul_one]
        obtain ⟨k, hk⟩ := two_dvd_pow (hw i).2
        obtain ⟨m, hm⟩ := hf'
        exact ⟨k - m - f₀, by rw [hk]; linear_combination -hm⟩)
    have e0 : ∀ i, (2 : ℤ) ^ (w i).1 * X (i + 1, 0) = a * X (i, 0) + b * X (i, 1) + N * c₀ :=
      fun i => by
        have h := congrFun hX (i, 0)
        rw [f0] at h
        simp only [Pi.smul_apply, smul_eq_mul, κ, ite_true] at h
        linarith
    have e1 : ∀ i, (2 : ℤ) ^ (w i).2 * X (i + 1, 1) = e * X (i, 0) + d * X (i, 1) + N * f₀ :=
      fun i => by
        have h := congrFun hX (i, 1)
        rw [f1] at h
        simp only [Pi.smul_apply, smul_eq_mul, κ, one_ne_zero, ite_false] at h
        linarith
    refine ⟨N, hN, fun i a => (X (i, a) : ℝ), ?_, ?_⟩
    · intro i
      rw [isStep_iff]
      have h0 := congrArg (Int.cast (R := ℝ)) (e0 i)
      have h1 := congrArg (Int.cast (R := ℝ)) (e1 i)
      push_cast at h0 h1
      simpa [HalvingFamily.matrix, HalvingFamily.base] using ⟨h0, h1⟩
    · intro hpos
      have hp : ∀ p, 0 < X p := fun p => Int.cast_pos.1 (hpos p.1 p.2)
      have hn : ∀ p, ((X p).natAbs : ℤ) = X p := fun p => Int.natAbs_of_nonneg (hp p).le
      refine ⟨fun i => (X (i, 0)).natAbs, fun i => (X (i, 1)).natAbs,
        fun i => ⟨Int.natAbs_odd.2 (hodd _), Int.natAbs_odd.2 (hodd _)⟩, fun i => ⟨?_, ?_⟩⟩
      · zify; simp only [← Int.natCast_natAbs, hn]; exact e0 i
      · zify; simp only [← Int.natCast_natAbs, hn]; exact e1 i
  | recurrence a b =>
    obtain ⟨-, -, hab⟩ := hF
    let f : (Fin L → ℤ) →ₗ[ℤ] (Fin L → ℤ) :=
      { toFun := fun X i => 2 ^ (w i).1 * X (i + 1) - (a * X i + b * X (i - 1))
        map_add' := fun X Y => by funext p; simp only [Pi.add_apply]; ring
        map_smul' := fun r X => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have f0 : ∀ X i, f X i = 2 ^ (w i).1 * X (i + 1) - (a * X i + b * X (i - 1)) := fun X i => rfl
    have hab' : Odd ((a : ℤ) + b) := by exact_mod_cast hab
    obtain ⟨N, hN, X, hX, hodd⟩ := exists_odd_multiple f (by
      intro V hV
      have h0 : ∀ i, (2 : ℤ) ∣ a * V i + b * V (i - 1) := fun i => by
        have := hV i
        rwa [f0, dvd_sub_right ((two_dvd_pow (hw i).1).mul_right _)] at this
      simp only [← even_iff_two_dvd, Int.even_add, Int.even_mul] at h0 ⊢
      rw [← Int.not_even_iff_odd, Int.even_add] at hab'
      by_cases ha : Even (a : ℤ)
      · have hb : ¬ Even (b : ℤ) := by tauto
        intro i
        have := h0 (i + 1)
        rw [add_sub_cancel_right] at this
        tauto
      · have hb : Even (b : ℤ) := by tauto
        intro i
        have := h0 i
        tauto) (fun _ => 1) (by
      intro i
      rw [f0]
      simp only [Pi.one_apply, mul_one]
      obtain ⟨k, hk⟩ := two_dvd_pow (hw i).1
      obtain ⟨m, hm⟩ := hab'
      exact ⟨k - m - 1, by rw [hk]; linear_combination -hm⟩)
    have e0 : ∀ i, (2 : ℤ) ^ (w i).1 * X (i + 1) = a * X i + b * X (i - 1) + N := fun i => by
      have h := congrFun hX i
      rw [f0] at h
      simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h
      linarith
    refine ⟨N, hN, fun i => ![(X i : ℝ), (X (i - 1) : ℝ)], ?_, ?_⟩
    · intro i
      rw [isStep_iff]
      have h0 := congrArg (Int.cast (R := ℝ)) (e0 i)
      push_cast at h0
      simpa [HalvingFamily.matrix, HalvingFamily.base, (hw i).2] using h0
    · intro hpos
      have hp : ∀ i, 0 < X i := fun i => by simpa using hpos i 0
      have hn : ∀ i, ((X i).natAbs : ℤ) = X i := fun i => Int.natAbs_of_nonneg (hp i).le
      refine ⟨fun i => (X i).natAbs, fun i => Int.natAbs_odd.2 (hodd _), fun i => ⟨(hw i).2, ?_⟩⟩
      zify; simp only [← Int.natCast_natAbs, hn]; exact e0 i

/-! ### Products of words -/

/-- The product `A_{m-1} ⋯ A_1 A_0`. -/
def rseg (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | m + 1 => A m * rseg A m

theorem ofFn_reverse_prod (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (List.ofFn fun i : Fin n => A i).reverse.prod = rseg A n := by
  induction n with
  | zero => simp [rseg]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, rseg, ← ih]
    rfl

theorem wordMatrix_eq_rseg (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} [NeZero L] (w : Fin L → ℕ × ℕ) :
    wordMatrix M w = rseg (fun k => letterMatrix (w (Fin.ofNat L k)) * M) L := by
  rw [← ofFn_reverse_prod, wordMatrix]
  congr 3
  funext i
  rw [show Fin.ofNat L (i : ℕ) = i by simp]

theorem letterMatrix_mul_ty {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) (l : ℕ × ℕ) :
    Ty i (letterMatrix l * M) := hM.diagMat_mul (by positivity) (by positivity)

theorem rseg_ty {i : Fin 2} {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ k, Ty i (A k)) :
    ∀ m, Ty i (rseg A (m + 1)) := by
  intro m
  induction m with
  | zero => simpa [rseg] using hA 0
  | succ m ih => exact (hA (m + 1)).mul ih

theorem wordMatrix_ty {i : Fin 2} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Ty i M) {L : ℕ} [NeZero L]
    (w : Fin L → ℕ × ℕ) : Ty i (wordMatrix M w) := by
  rw [wordMatrix_eq_rseg]
  obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have := rseg_ty (fun k => letterMatrix_mul_ty hM (w (Fin.ofNat L k))) m
  rwa [← hm] at this

/-! ### The real part of the criterion -/

section Chain

variable {M : Matrix (Fin 2) (Fin 2) ℝ} {i₀ : Fin 2} (hM : Ty i₀ M) {κ : Fin 2 → ℝ}
  (hκ : ∀ a, 0 ≤ κ a) (hκ' : ∃ a, 0 < κ a) {L : ℕ} [NeZero L] {w : Fin L → ℕ × ℕ}
  {z : Fin L → Fin 2 → ℝ} (hz : ∀ i, IsStep M κ (w i) (z i) (z (i + 1)))

include hM hκ hκ' hz

/-- The state form of Lemma 6.1, iterated once around the lap. -/
theorem chain_iterate : ∃ v : Fin 2 → ℝ, (∀ a, 0 ≤ v a) ∧ (∃ a, 0 < v a) ∧
    z 0 = wordMatrix M w *ᵥ z 0 + v := by
  have hd : ∀ (l : ℕ × ℕ) (y : Fin 2 → ℝ) (a : Fin 2), (letterMatrix l *ᵥ y) a =
      (if a = 0 then (1 / 2) ^ l.1 else (1 / 2) ^ l.2) * y a := by
    intro l y a
    fin_cases a <;> simp [letterMatrix, diagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ m, ∃ v : Fin 2 → ℝ, (∀ a, 0 ≤ v a) ∧ (0 < m → ∃ a, 0 < v a) ∧
      z (Fin.ofNat L m) = rseg (fun k => letterMatrix (w (Fin.ofNat L k)) * M) m *ᵥ z 0 + v := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun _ => le_rfl, fun h => absurd h (lt_irrefl _), ?_⟩
      rw [show Fin.ofNat L 0 = 0 from Fin.ext (by simp)]
      simp [rseg]
    | succ m ih =>
      obtain ⟨v, hv, -, he⟩ := ih
      have hs := hz (Fin.ofNat L m)
      rw [IsStep, he] at hs
      have h1 : Fin.ofNat L (m + 1) = Fin.ofNat L m + 1 := by
        apply Fin.ext
        simp [Fin.ofNat, Fin.val_add]
      have hMv : ∀ a, 0 ≤ (M *ᵥ v) a := fun a => by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun b _ => mul_nonneg (hM.nonneg a b) (hv b)
      refine ⟨letterMatrix (w (Fin.ofNat L m)) *ᵥ (M *ᵥ v + κ), ?_, ?_, ?_⟩
      · intro a
        rw [hd]
        have := hMv a
        have := hκ a
        exact mul_nonneg (by split_ifs <;> positivity) (add_nonneg (hMv a) (hκ a))
      · intro _
        obtain ⟨a, ha⟩ := hκ'
        refine ⟨a, ?_⟩
        rw [hd]
        exact mul_pos (by split_ifs <;> positivity) (add_pos_of_nonneg_of_pos (hMv a) ha)
      · rw [h1, hs, rseg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
          ← add_assoc, ← Matrix.mulVec_add M]
  obtain ⟨v, h1, h2, h3⟩ := key L
  refine ⟨v, h1, h2 (NeZero.pos L), ?_⟩
  rw [wordMatrix_eq_rseg]
  rwa [show Fin.ofNat L L = 0 from Fin.ext (by simp)] at h3

/-- The step with the positive left eigenvector `l` in the proof of the first claim of Theorem B. -/
theorem chain_left : ∃ l : Fin 2 → ℝ, (∀ a, 0 < l a) ∧
    0 < (1 - specRadius (wordMatrix M w)) * (l 0 * z 0 0 + l 1 * z 0 1) := by
  obtain ⟨v, hv, ⟨a, ha⟩, he⟩ := chain_iterate hM hκ hκ' hz
  have hP := wordMatrix_ty hM w
  obtain ⟨l, hl, hle⟩ := exists_left _ hP.nonneg hP.off01 hP.off10
  refine ⟨l, hl, ?_⟩
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  have f0 := congrFun hle 0
  have f1 := congrFun hle 1
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at e0 e1 f0 f1
  have : (1 - specRadius (wordMatrix M w)) * (l 0 * z 0 0 + l 1 * z 0 1) = l 0 * v 0 + l 1 * v 1 := by
    linear_combination (l 0) * e0 + (l 1) * e1 + (z 0 0) * f0 + (z 0 1) * f1
  rw [this]
  have h0 := mul_nonneg (hl 0).le (hv 0)
  have h1 := mul_nonneg (hl 1).le (hv 1)
  have hp := mul_pos (hl a) ha
  fin_cases a
  · exact add_pos_of_pos_of_nonneg hp h1
  · exact add_pos_of_nonneg_of_pos h0 hp

/-- The converse direction of the first claim of Theorem B: the solution is positive. -/
theorem chain_pos (hr : specRadius (wordMatrix M w) < 1) : ∀ i a, 0 < z i a := by
  obtain ⟨v, hv, ⟨a, ha⟩, he⟩ := chain_iterate hM hκ hκ' hz
  have hP := wordMatrix_ty hM w
  have h0 : ∀ a, 0 < z 0 a := by
    have hroot := specRadius_root _ hP.nonneg
    have htr := trace_le_two_mul _ hP.nonneg
    have p01 := hP.off01
    have p10 := hP.off10
    rw [Matrix.trace_fin_two] at hroot htr
    rw [Matrix.det_fin_two] at hroot
    set X := wordMatrix M w
    set r := specRadius X
    have hprod : (r - X 0 0) * (r - X 1 1) = X 0 1 * X 1 0 := by linear_combination hroot
    have hpp := mul_pos p01 p10
    have g0 : 0 < r - X 0 0 := by
      by_contra hc
      have : 0 ≤ r - X 1 1 := by linarith
      nlinarith
    have g1 : 0 < r - X 1 1 := by
      by_contra hc
      nlinarith
    have hD : 0 < (1 - X 0 0) * (1 - X 1 1) - X 0 1 * X 1 0 := by
      rw [← hprod]; nlinarith
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply] at e0 e1
    have k0 : ((1 - X 0 0) * (1 - X 1 1) - X 0 1 * X 1 0) * z 0 0 =
        (1 - X 1 1) * v 0 + X 0 1 * v 1 := by
      linear_combination (1 - X 1 1) * e0 + X 0 1 * e1
    have k1 : ((1 - X 0 0) * (1 - X 1 1) - X 0 1 * X 1 0) * z 0 1 =
        X 1 0 * v 0 + (1 - X 0 0) * v 1 := by
      linear_combination X 1 0 * e0 + (1 - X 0 0) * e1
    have q0 : 0 < 1 - X 0 0 := by linarith
    have q1 : 0 < 1 - X 1 1 := by linarith
    have v0 := hv 0
    have v1 := hv 1
    have r0 : 0 < (1 - X 1 1) * v 0 + X 0 1 * v 1 := by
      fin_cases a
      · exact add_pos_of_pos_of_nonneg (mul_pos q1 ha) (mul_nonneg p01.le v1)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg q1.le v0) (mul_pos p01 ha)
    have r1 : 0 < X 1 0 * v 0 + (1 - X 0 0) * v 1 := by
      fin_cases a
      · exact add_pos_of_pos_of_nonneg (mul_pos p10 ha) (mul_nonneg q0.le v1)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg p10.le v0) (mul_pos q0 ha)
    rw [Fin.forall_fin_two]
    exact ⟨pos_of_mul_pos_right (by rw [k0]; exact r0) hD.le,
      pos_of_mul_pos_right (by rw [k1]; exact r1) hD.le⟩
  have step : ∀ i, (∀ a, 0 < z i a) → ∀ a, 0 < z (i + 1) a := by
    intro i hi
    have h1 := (isStep_iff _ _ _ _ _).1 (hz i)
    have m := hM.mulVec_pos hi
    have m0 := m 0
    have m1 := m 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at m0 m1
    rw [Fin.forall_fin_two]
    exact ⟨pos_of_mul_pos_right (by rw [h1.1]; linarith [hκ 0]) (by positivity : (0 : ℝ) ≤ 2 ^ (w i).1),
      pos_of_mul_pos_right (by rw [h1.2]; linarith [hκ 1]) (by positivity : (0 : ℝ) ≤ 2 ^ (w i).2)⟩
  have all : ∀ m : ℕ, ∀ a, 0 < z (Fin.ofNat L m) a := by
    intro m
    induction m with
    | zero => rwa [show Fin.ofNat L 0 = 0 from Fin.ext (by simp)]
    | succ m ih =>
      have h1 : Fin.ofNat L (m + 1) = Fin.ofNat L m + 1 := by
        apply Fin.ext
        simp [Fin.ofNat, Fin.val_add]
      rw [h1]
      exact step _ ih
  intro i
  have := all i
  rwa [show Fin.ofNat L (i : ℕ) = i by simp] at this

end Chain

section Criterion

variable {F : HalvingFamily} (hF : F.IsValid) {L : ℕ} [NeZero L] (w : Fin L → ℕ × ℕ)
  (hw : ∀ i, F.IsLetter (w i))

include hF

theorem base_scaled {N : ℕ} (hN : Odd N) :
    (∀ a, 0 ≤ ((N : ℝ) • F.base) a) ∧ ∃ a, 0 < ((N : ℝ) • F.base) a := by
  obtain ⟨h1, a, h2⟩ := hF.base_nonneg
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN.pos
  exact ⟨fun a => mul_nonneg hN'.le (h1 a), a, mul_pos hN' h2⟩

include hw

/-- Lemma 6.3. -/
theorem specRadius_word_ne_one : specRadius (wordMatrix F.matrix w) ≠ 1 := by
  intro h
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  obtain ⟨N, hN, z, hz, -⟩ := exists_odd_solution hF w hw
  obtain ⟨l, -, hpos⟩ := chain_left hM (base_scaled hF hN).1 (base_scaled hF hN).2 hz
  rw [h] at hpos
  simp at hpos

/-- The first claim of Theorem B. -/
theorem realizable_iff : F.Realizable w ↔ specRadius (wordMatrix F.matrix w) < 1 := by
  obtain ⟨i₀, hM⟩ := hF.exists_ty
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨z, hpos, hz⟩ := IsLapWord.states h
    obtain ⟨l, hl, h1⟩ := chain_left hM (base_scaled hF hN).1 (base_scaled hF hN).2 hz
    have h2 : 0 < l 0 * z 0 0 + l 1 * z 0 1 :=
      add_pos (mul_pos (hl 0) (hpos 0 0)) (mul_pos (hl 1) (hpos 0 1))
    linarith [pos_of_mul_pos_left h1 h2.le]
  · intro h
    obtain ⟨N, hN, z, hz, hlap⟩ := exists_odd_solution hF w hw
    exact ⟨N, hN, hlap (chain_pos hM (base_scaled hF hN).1 (base_scaled hF hN).2 hz h)⟩

end Criterion

end SignDetDecidesCyclicOrderMaximizesSpectral
