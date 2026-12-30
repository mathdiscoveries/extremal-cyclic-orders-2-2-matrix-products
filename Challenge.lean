/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The sign of det M decides which cyclic order maximizes the spectral radius of a product of matrices D_i M, for a nonnegative 2 by 2 matrix M and positive diagonal D_i

The statements to be proved, with the definitions they use. The proofs in this file are placeholders;
the library `SignDetDecidesCyclicOrderMaximizesSpectral` is to supply them.

Here `M` is a real 2 by 2 matrix, `D_i = diag(s_i, t_i)` a diagonal matrix with positive
diagonal entries except in the unrestricted four-letter identity, `ρ` the spectral radius and
`log₂` the logarithm to base `2`. The last theorem of the file states everything together.
-/

@[expose] public section

namespace SignDetDecidesCyclicOrderMaximizesSpectral

open Filter Topology

/-! ## 1. Matrices and cyclic arrangements -/

/-- The 2 by 2 diagonal matrix `diag(s, t)`. -/
def diagMat (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s, 0; 0, t]

/-- The spectral radius `ρ(X)` of a real 2 by 2 matrix: the largest absolute value of a complex
eigenvalue of `X`. It is Mathlib's `spectralRadius` over `ℂ`, read as a real number. For this 2 by 2
matrix that is the supremum of `‖z‖` over the complex eigenvalues `z`, of which there are one or
two, so the supremum is a finite maximum. -/
noncomputable def specRadius (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (spectralRadius ℂ (X.map (algebraMap ℝ ℂ))).toReal

/-- The product `D_{g(0)} M D_{g(1)} M ⋯ D_{g(n-1)} M` of a cyclic arrangement `g` of `n` indices, where
`D_i = diag(s_i, t_i)`. Positions and indices are both numbered by `Fin n`, that is, from `0`. In the
numbering of the text, from `1`, this is `D_{g(1)} M D_{g(2)} M ⋯ D_{g(n)} M`. -/
def cyclicProduct (M : Matrix (Fin 2) (Fin 2) ℝ) {n : ℕ} (s t : Fin n → ℝ)
    (g : Equiv.Perm (Fin n)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (List.ofFn fun k => diagMat (s (g k)) (t (g k)) * M).prod

/-- `i` and `j` are neighbours in the cyclic arrangement `g(0), …, g(n - 1)`: they stand at two
consecutive positions `k` and `k + 1`, in one order or the other. Addition in `Fin n` is modulo `n`,
so the last position is followed by the first one. -/
def Neighbours {n : ℕ} [NeZero n] (g : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  ∃ k : Fin n, (g k = i ∧ g (k + 1) = j) ∨ (g k = j ∧ g (k + 1) = i)

/-- The arrangement `g` runs along the cycle `C-`. With the labels `1, …, n` of the text, where the
index `i : Fin n` has the label `i + 1`, two labels `p < q` are neighbours exactly when `p + q = n`,
or `p + q = n + 2`, or `{p, q} = {1, n}`, or `n` is even and `{p, q} = {n/2, n/2 + 1}`.
For `n = 6` this is the cycle `1, 6, 2, 4, 3, 5`. -/
def IsCMinus {n : ℕ} [NeZero n] (g : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j →
    (Neighbours g i j ↔
      ((i : ℕ) + 1) + ((j : ℕ) + 1) = n ∨
      ((i : ℕ) + 1) + ((j : ℕ) + 1) = n + 2 ∨
      ((i : ℕ) + 1 = 1 ∧ (j : ℕ) + 1 = n) ∨
      (Even n ∧ (i : ℕ) + 1 = n / 2 ∧ (j : ℕ) + 1 = n / 2 + 1))

/-- The arrangement `g` runs along the cycle `C+`. With the labels `1, …, n` of the text, where the
index `i : Fin n` has the label `i + 1`, two labels `p < q` are neighbours exactly when `q - p = 2`,
or `{p, q} = {1, 2}`, or `{p, q} = {n - 1, n}`. For `n = 6` this is the cycle `1, 3, 5, 6, 4, 2`. -/
def IsCPlus {n : ℕ} [NeZero n] (g : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j →
    (Neighbours g i j ↔
      (j : ℕ) + 1 = ((i : ℕ) + 1) + 2 ∨
      ((i : ℕ) + 1 = 1 ∧ (j : ℕ) + 1 = 2) ∨
      ((i : ℕ) + 1 = n - 1 ∧ (j : ℕ) + 1 = n))

/-! ## 2. The two families of halving maps

A letter is a pair `(w, v)` of natural numbers, with the diagonal matrix `diag(2^-w, 2^-v)`. For the
coupled maps (B1) `w` and `v` are the numbers of halvings in the two coordinates, both positive. For
the recurrence (B2) the letter `w ≥ 1` of the text is written as the pair `(w, 0)`, whose matrix is
`diag(2^-w, 1)`. -/

/-- `odd(N)`: the number `N` divided by the largest power of `2` that divides it (for `N ≥ 1`). -/
def oddPart (N : ℕ) : ℕ :=
  N / 2 ^ padicValNat 2 N

/-- One member of one of the two families, with its base offsets.

* `coupled a b e d c₀ f₀` is family (B1) for `M = [[a, b], [e, d]]` and base offsets `c₀, f₀`:
  `x' = odd(a x + b y + N c₀)`, `y' = odd(e x + d y + N f₀)`.
* `recurrence a b` is family (B2) for `M = [[a, b], [1, 0]]` and base offset `1`:
  `x_{n+1} = odd(a x_n + b x_{n-1} + N)`. -/
inductive HalvingFamily : Type
  | coupled (a b e d c₀ f₀ : ℕ)
  | recurrence (a b : ℕ)

/-- The hypotheses on the coefficients. For (B1): `b, e ≥ 1`, `(a, d) ≠ (0, 0)`, `det M = a d - b e` is
odd, the base offsets are not both `0`, and `c₀ = a + b`, `f₀ = e + d` modulo `2`. For (B2):
`a, b ≥ 1` and `a + b` is odd. -/
def HalvingFamily.IsValid : HalvingFamily → Prop
  | .coupled a b e d c₀ f₀ =>
      1 ≤ b ∧ 1 ≤ e ∧ (a ≠ 0 ∨ d ≠ 0) ∧ Odd ((a : ℤ) * d - (b : ℤ) * e) ∧
        (c₀ ≠ 0 ∨ f₀ ≠ 0) ∧ c₀ ≡ a + b [MOD 2] ∧ f₀ ≡ e + d [MOD 2]
  | .recurrence a b => 1 ≤ a ∧ 1 ≤ b ∧ Odd (a + b)

/-- The matrix `M` of the family: `[[a, b], [e, d]]` for (B1) and `[[a, b], [1, 0]]` for (B2). -/
def HalvingFamily.matrix : HalvingFamily → Matrix (Fin 2) (Fin 2) ℝ
  | .coupled a b e d _ _ => !![(a : ℝ), (b : ℝ); (e : ℝ), (d : ℝ)]
  | .recurrence a b => !![(a : ℝ), (b : ℝ); 1, 0]

/-- The letters of the family: pairs `(w, v)` with `w, v ≥ 1` for (B1), and pairs `(w, 0)` with
`w ≥ 1`, which stand for the letter `w`, for (B2). -/
def HalvingFamily.IsLetter : HalvingFamily → ℕ × ℕ → Prop
  | .coupled _ _ _ _ _ _, l => 1 ≤ l.1 ∧ 1 ≤ l.2
  | .recurrence _ _, l => 1 ≤ l.1 ∧ l.2 = 0

/-- `w` is the halving word of a closed lap of length `L ≥ 1`, for the offsets `N c₀` and `N f₀` in
(B1) and `N` in (B2). A closed lap is a family of positive odd integers indexed by the positions `i`
modulo `L` (addition and subtraction in `Fin L` are modulo `L`) with

* (B1) `2^{w_i} x_{i+1} = a x_i + b y_i + N c₀` and `2^{v_i} y_{i+1} = e x_i + d y_i + N f₀`;
* (B2) `2^{w_i} x_{i+1} = a x_i + b x_{i-1} + N`, where the letter `w_i` is written `(w_i, 0)`.

An odd natural number is positive. The length `L` need not be the least period. -/
def HalvingFamily.IsLapWord (F : HalvingFamily) (N : ℕ) {L : ℕ} [NeZero L]
    (w : Fin L → ℕ × ℕ) : Prop :=
  match F with
  | .coupled a b e d c₀ f₀ =>
      ∃ x y : Fin L → ℕ, (∀ i, Odd (x i) ∧ Odd (y i)) ∧
        ∀ i, 2 ^ (w i).1 * x (i + 1) = a * x i + b * y i + N * c₀ ∧
          2 ^ (w i).2 * y (i + 1) = e * x i + d * y i + N * f₀
  | .recurrence a b =>
      ∃ x : Fin L → ℕ, (∀ i, Odd (x i)) ∧
        ∀ i, (w i).2 = 0 ∧ 2 ^ (w i).1 * x (i + 1) = a * x i + b * x (i - 1) + N

/-- The word `w` is realizable: for some positive odd `N`, which may depend on the word, it is the
halving word of a closed lap for the base offsets multiplied by `N`. -/
def HalvingFamily.Realizable (F : HalvingFamily) {L : ℕ} [NeZero L] (w : Fin L → ℕ × ℕ) : Prop :=
  ∃ N : ℕ, Odd N ∧ F.IsLapWord N w

/-- The matrix `D_{(w,v)} = diag(2^-w, 2^-v)` of a letter. -/
noncomputable def letterMatrix (l : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagMat ((1 / 2) ^ l.1) ((1 / 2) ^ l.2)

/-- The ratio `t/s = 2^{w-v}` of the second to the first diagonal entry of the matrix of a letter, by
which letters are ranked. -/
noncomputable def ratio (l : ℕ × ℕ) : ℝ :=
  (1 / 2) ^ l.2 / (1 / 2) ^ l.1

/-- The product `P = D_{l_L} M ⋯ D_{l_2} M D_{l_1} M` of a word, in time order from right to left. -/
noncomputable def wordMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (List.ofFn fun i => letterMatrix (w i) * M).reverse.prod

/-- The total number `S` of halvings of a word: the sum of all `w_i + v_i` (in (B2) `v_i = 0`). -/
def totalHalvings {L : ℕ} (w : Fin L → ℕ × ℕ) : ℕ :=
  ∑ i, ((w i).1 + (w i).2)

/-! ## 3. Rates of long words -/

/-- `r_k = log₂ ρ(D_k M)`. -/
noncomputable def letterRate (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ × ℕ) : ℝ :=
  Real.logb 2 (specRadius (letterMatrix k * M))

/-- `h(k, l) = (1/2) log₂ ρ(D_k M D_l M)`. -/
noncomputable def pairRate (M : Matrix (Fin 2) (Fin 2) ℝ) (k l : ℕ × ℕ) : ℝ :=
  1 / 2 * Real.logb 2 (specRadius (letterMatrix k * M * letterMatrix l * M))

/-- `rate(w) = (1/L) log₂ ρ(P(w))` for a word `w` of length `L ≥ 1`. For `L = 0` the formula gives `0`
in Lean. -/
noncomputable def wordRate (M : Matrix (Fin 2) (Fin 2) ℝ) {L : ℕ} (w : Fin L → ℕ × ℕ) : ℝ :=
  1 / (L : ℝ) * Real.logb 2 (specRadius (wordMatrix M w))

/-- `μ` gives each letter of `K` a positive rational weight, with total `1`. So `K` is not empty.
Values of `μ` outside `K` play no role. -/
def IsFrequencyVector (K : Finset (ℕ × ℕ)) (μ : ℕ × ℕ → ℚ) : Prop :=
  (∀ k ∈ K, 0 < μ k) ∧ ∑ k ∈ K, μ k = 1

/-- `ks` lists the letters of `K`, each once, in an order in which the ratio `t/s` is nondecreasing.
Letters with equal ratio may come in any order. -/
def IsRanking (K : Finset (ℕ × ℕ)) (ks : List (ℕ × ℕ)) : Prop :=
  ks.Nodup ∧ ks.toFinset = K ∧ ks.Pairwise fun k l => ratio k ≤ ratio l

/-- `m(μ) = ∑_k μ_k r_k`. -/
noncomputable def meanRate (M : Matrix (Fin 2) (Fin 2) ℝ) (K : Finset (ℕ × ℕ)) (μ : ℕ × ℕ → ℚ) : ℝ :=
  ∑ k ∈ K, (μ k : ℝ) * letterRate M k

/-- The quantile function `q(u)`, for `0 < u ≤ 1`: the first letter of the list `ks` at which the
cumulative weight reaches `u`. Here `i` is the least index with `u ≤ μ(ks_0) + ⋯ + μ(ks_i)`. If there is no
such index, Lean takes `i = 0`. The default letter `(0, 0)` is used only if the list `ks` is empty. -/
noncomputable def quantile (μ : ℕ × ℕ → ℚ) (ks : List (ℕ × ℕ)) (u : ℝ) : ℕ × ℕ :=
  ks.getD (sInf {i : ℕ | u ≤ ((ks.take (i + 1)).map fun k => (μ k : ℝ)).sum}) (0, 0)

/-- `M(μ) = ∫₀¹ h(q(u), q(1 - u)) du`, where `q` is the quantile function for the ranking `ks`. -/
noncomputable def upperRate (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℕ × ℕ → ℚ) (ks : List (ℕ × ℕ)) : ℝ :=
  ∫ u in (0 : ℝ)..1, pairRate M (quantile μ ks u) (quantile μ ks (1 - u))

/-- The word `w` of length `L` has letter frequencies exactly `μ`: its letters are in `K` and each
`k` in `K` occurs `L μ_k` times. The empty word, with `L = 0`, meets this condition too, so the statements
about single words assume `L ≥ 1`. -/
def HasFrequencies (K : Finset (ℕ × ℕ)) (μ : ℕ × ℕ → ℚ) {L : ℕ} (w : Fin L → ℕ × ℕ) : Prop :=
  (∀ i, w i ∈ K) ∧ ∀ k ∈ K, ((Finset.univ.filter fun i => w i = k).card : ℚ) = L * μ k

/-- Every `L μ_k` is an integer (it is not negative). An integer `L ≥ 1` with this property is an
admissible length. The number `0` has the property too, so the statements of Part C assume `L ≥ 1` next
to it. -/
def IsAdmissible (K : Finset (ℕ × ℕ)) (μ : ℕ × ℕ → ℚ) (L : ℕ) : Prop :=
  ∀ k ∈ K, ∃ m : ℕ, (L : ℚ) * μ k = m

/-- The set of limits of `rate(w)` as the length tends to infinity: the real numbers `x` to which
`rate(w_j)` converges for some sequence of words `w_j` with frequencies exactly `μ` and lengths
tending to infinity. Only finitely many of these words can be empty, and they do not change the limit. -/
def rateLimits (M : Matrix (Fin 2) (Fin 2) ℝ) (K : Finset (ℕ × ℕ)) (μ : ℕ × ℕ → ℚ) : Set ℝ :=
  {x | ∃ (L : ℕ → ℕ) (w : ∀ j, Fin (L j) → ℕ × ℕ), (∀ j, HasFrequencies K μ (w j)) ∧
    Tendsto L atTop atTop ∧ Tendsto (fun j => wordRate M (w j)) atTop (𝓝 x)}

/-! ## 4. Cycles of the recurrence -/

/-- `x` is a cycle of positive odd integers, of length `L ≥ 1`, of the recurrence
`x_{n+1} = odd(a x_n + b x_{n-1} + c)`. Positions are read modulo `L`, and `L` need not be the least
period. -/
def IsCycle (a b c : ℕ) {L : ℕ} [NeZero L] (x : Fin L → ℕ) : Prop :=
  ∀ i, Odd (x i) ∧ x (i + 1) = oddPart (a * x i + b * x (i - 1) + c)

/-- The total number `S` of halvings along the cycle `x`: the sum over the positions `i` of the
exponent of `2` in `a x_i + b x_{i-1} + c`. -/
def cycleHalvings (a b c : ℕ) {L : ℕ} [NeZero L] (x : Fin L → ℕ) : ℕ :=
  ∑ i, padicValNat 2 (a * x i + b * x (i - 1) + c)

/-- `θ(a, b) = j + r_j / (r_j - r_{j+1})`, where `j` is the integer part of `log₂(a + b)` and
`r_k = log₂ ρ(D_k M)` for `M = [[a, b], [1, 0]]` and `D_k = diag(2^-k, 1)`. -/
noncomputable def halvingFloor (a b : ℕ) : ℝ :=
  let j : ℕ := ⌊Real.logb 2 ((a : ℝ) + b)⌋₊
  let r : ℕ → ℝ := fun k => letterRate (HalvingFamily.recurrence a b).matrix (k, 0)
  j + r j / (r j - r (j + 1))

/-! ## 5. The statements -/

/-! ### A. Cyclic arrangements -/

/-- **The cycles `C-` and `C+`.** For every `n ≥ 3` there is an arrangement of `n` indices that runs along
`C-`, and the arrangement `1, 3, 5, …, 6, 4, 2` (odd labels upwards, then even labels downwards) runs
along `C+`: at the position `k = 0, …, n - 1` it has the label `2k + 1` if `2k < n`, and the label
`2(n - k)` otherwise. -/
theorem extremal_cycles_exist (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (∃ g : Equiv.Perm (Fin n), IsCMinus g) ∧
    ∃ g : Equiv.Perm (Fin n), IsCPlus g ∧
      ∀ k : Fin n, (g k : ℕ) + 1 = if 2 * (k : ℕ) < n then 2 * (k : ℕ) + 1 else 2 * (n - (k : ℕ)) := by
  sorry

/-- **Trace and spectral radius depend only on the cycle.** Let `M` be nonnegative, `n ≥ 3` and all
`s_i, t_i > 0`. If two arrangements have the same pairs of neighbours, then their products have the
same trace and the same spectral radius. In particular rotations and the reversal change neither. -/
theorem cycle_determines_product (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (g g' : Equiv.Perm (Fin n)) (hg : ∀ i j, Neighbours g i j ↔ Neighbours g' i j) :
    (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
    specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g') := by
  sorry

/-- **Part A (i).** Let `M` be a real 2 by 2 matrix with nonnegative entries, `n ≥ 3`, and let the
positive diagonal matrices `D_i = diag(s_i, t_i)` be numbered with `t_i / s_i` nondecreasing. If
`det M < 0`, then the trace and the spectral radius of the cyclic product are both maximal at the
cycle `C-`. -/
theorem partA_det_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hrank : Monotone fun i => t i / s i) (hdet : M.det < 0)
    (g : Equiv.Perm (Fin n)) (hg : IsCMinus g) (g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) := by
  sorry

/-- **Part A (ii).** Let `M` be a real 2 by 2 matrix with nonnegative entries, `n ≥ 3`, and let the
positive diagonal matrices `D_i = diag(s_i, t_i)` be numbered with `t_i / s_i` nondecreasing. If
`det M > 0`, then the trace and the spectral radius of the cyclic product are both maximal at the
cycle `C+`. -/
theorem partA_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hrank : Monotone fun i => t i / s i) (hdet : 0 < M.det)
    (g : Equiv.Perm (Fin n)) (hg : IsCPlus g) (g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
      specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g) := by
  sorry

/-- **Part A (iii).** Let `M` be nonnegative, `n ≥ 3` and all `s_i, t_i > 0`. If `det M = 0`, then the
trace and the spectral radius of the cyclic product do not depend on the arrangement. -/
theorem partA_det_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hdet : M.det = 0) (g g' : Equiv.Perm (Fin n)) :
    (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
    specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g') := by
  sorry

/-- **The four-letter identity.** For every real 2 by 2 matrix `M = [[α, β], [γ, δ]]`,
`D_a = diag(s_a, t_a)` and `D_b = diag(s_b, t_b)`,
`Z(a,b,a,b) - Z(a,a,b,b) = -det(M) β γ (s_a t_b - s_b t_a)²`. No sign condition is needed. -/
theorem four_letter_identity (M : Matrix (Fin 2) (Fin 2) ℝ) (sa ta sb tb : ℝ) :
    (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace -
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace =
      -M.det * (M 0 1 * M 1 0) * (sa * tb - sb * ta) ^ 2 := by
  sorry

/-- **The sign condition is exact.** Let `M` be nonnegative with `β γ > 0`, and let `D_a, D_b` be
diagonal matrices with positive entries and `t_a / s_a ≠ t_b / s_b`, each used twice.

* If `det M > 0`, the trace and the spectral radius of the product along `a,b,a,b` are both strictly
  smaller than those along `a,a,b,b`. If `det M < 0`, both are strictly larger.
* Suppose moreover `t_a / s_a < t_b / s_b`, and number the four matrices `D_1 = D_2 = D_a`,
  `D_3 = D_4 = D_b`. If `det M > 0`, trace and spectral radius are both strictly smaller at `C-` than
  at `C+`. If `det M < 0`, both are strictly smaller at `C+` than at `C-`. -/
theorem sign_condition_exact (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hoff : 0 < M 0 1 * M 1 0) (sa ta sb tb : ℝ) (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb) (htb : 0 < tb)
    (hne : ta / sa ≠ tb / sb) :
    (0 < M.det →
      (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace ∧
      specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M) <
        specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M)) ∧
    (M.det < 0 →
      (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace <
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace ∧
      specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M) <
        specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M)) ∧
    (ta / sa < tb / sb → ∀ g g' : Equiv.Perm (Fin 4), IsCMinus g → IsCPlus g' →
      (0 < M.det →
        (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace <
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace ∧
        specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g) <
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g')) ∧
      (M.det < 0 →
        (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace <
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace ∧
        specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g') <
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g))) := by
  sorry

/-! ### B. Closed laps -/

/-- **Lap equations and the coupled map (B1).** Let `b, e ≥ 1` and let `x_i, y_i` be positive odd
integers indexed modulo `L ≥ 1`. The lap equations with exponents `(w_i, v_i)` hold if and only if the
map `(x, y) ↦ (odd(a x + b y + c), odd(e x + d y + f))` sends each state to the next one and `w_i, v_i`
are the exponents of `2` that it divides out. -/
theorem coupled_lap_iff_map (a b e d c f : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (L : ℕ) [NeZero L]
    (x y : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (w : Fin L → ℕ × ℕ) :
    (∀ i, 2 ^ (w i).1 * x (i + 1) = a * x i + b * y i + c ∧
        2 ^ (w i).2 * y (i + 1) = e * x i + d * y i + f) ↔
      ∀ i, (x (i + 1) = oddPart (a * x i + b * y i + c) ∧
          y (i + 1) = oddPart (e * x i + d * y i + f)) ∧
        (w i).1 = padicValNat 2 (a * x i + b * y i + c) ∧
        (w i).2 = padicValNat 2 (e * x i + d * y i + f) := by
  sorry

/-- **Lap equations and the recurrence (B2).** Let `a, b ≥ 1` and let `x_i` be positive odd integers
indexed modulo `L ≥ 1`. The lap equations with exponents `w_i` hold if and only if `x` is a cycle of
`x_{n+1} = odd(a x_n + b x_{n-1} + c)` and `w_i` is the exponent of `2` divided out at step `i`. -/
theorem recurrence_lap_iff_cycle (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℕ) [NeZero L]
    (x : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (w : Fin L → ℕ) :
    (∀ i, 2 ^ w i * x (i + 1) = a * x i + b * x (i - 1) + c) ↔
      IsCycle a b c x ∧ ∀ i, w i = padicValNat 2 (a * x i + b * x (i - 1) + c) := by
  sorry

/-- **Halving words consist of letters.** For a family with the stated hypotheses and an odd
multiplier `N`, every halving word of a closed lap uses only letters of the family, so every number of
halvings is at least `1`. -/
theorem lap_word_letters (F : HalvingFamily) (hF : F.IsValid) (N : ℕ) (hN : Odd N) (L : ℕ) [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : F.IsLapWord N w) :
    ∀ i, F.IsLetter (w i) := by
  sorry

/-- **Part B, the criterion.** For a word of `L ≥ 1` letters of a family (B1) or (B2), let `P` be its
product, `S` its total number of halvings and `Q = 2^S P`. The word is realizable if and only if
`ρ(P) < 1`, and this holds if and only if both `tr Q < 2^S + (det M)^L` and `|det M|^L < 2^S`. -/
theorem partB_realizable_iff (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L]
    (w : Fin L → ℕ × ℕ) (hw : ∀ i, F.IsLetter (w i)) :
    (F.Realizable w ↔ specRadius (wordMatrix F.matrix w) < 1) ∧
    (specRadius (wordMatrix F.matrix w) < 1 ↔
      ((2 : ℝ) ^ totalHalvings w • wordMatrix F.matrix w).trace <
          2 ^ totalHalvings w + F.matrix.det ^ L ∧
        |F.matrix.det| ^ L < 2 ^ totalHalvings w) := by
  sorry

/-- **Part B, one ordering decides.** Let `l_1, …, l_L` be `L ≥ 3` letters of a family, repetitions
allowed, numbered with `t/s` nondecreasing. The orderings of this multiset are the words `l ∘ σ` for
the permutations `σ`. The determinant of `M` is not `0`. If `det M < 0`, every ordering is realizable
if and only if the ordering along `C-` is; if `det M > 0`, every ordering is realizable if and only if
the ordering along `C+` is. -/
theorem partB_one_ordering (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (l : Fin L → ℕ × ℕ) (hl : ∀ i, F.IsLetter (l i)) (hrank : Monotone fun i => ratio (l i)) :
    F.matrix.det ≠ 0 ∧
    (F.matrix.det < 0 → ∀ g : Equiv.Perm (Fin L), IsCMinus g →
      ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) ∧
    (0 < F.matrix.det → ∀ g : Equiv.Perm (Fin L), IsCPlus g →
      ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) := by
  sorry

/-! ### C. Long words -/

/-- **Part C (i).** Let `K` be a finite set of letters of a family (B1) or (B2), `μ` a rational
frequency vector on `K` with all `μ_k > 0`, and `ks` any ranking of `K` by `t/s`. Suppose `det M < 0`.

* Every word `w` of length `L ≥ 1` with frequencies exactly `μ` has `m(μ) ≤ rate(w) ≤ M(μ)`, and the
  left inequality is strict if and only if not all letters of `w` have the same `t/s`.
* The set of limits of `rate(w)` as `L → ∞` is exactly `[m(μ), M(μ)]`.
* If `m(μ) ≥ 0`, no such word is realizable. If `M(μ) ≤ 0`, every such word of
  length `L ≥ 1` is realizable.
* If `m(μ) < 0 < M(μ)`, then at every admissible length `L ≥ 1` above a bound both kinds of word
  occur. The bound is chosen before the family `F'`, which may be any valid family with the same matrix `M`
  for which the members of `K` are letters. So it depends only on `M`, `K` and `μ`. -/
theorem partC_det_neg (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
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
  sorry

/-- **Part C (ii).** Let `K` be a finite set of letters of a family and `μ` a rational frequency vector
on `K` with all `μ_k > 0`. Suppose `det M > 0` (this occurs only in (B1), since `det M = -b < 0` in
(B2)).

* Every word `w` of length `L ≥ 1` with frequencies exactly `μ` has `rate(w) ≤ m(μ)`, and the
  inequality is strict if and only if not all letters of `w` have the same `t/s`.
* `m(μ)` is the supremum of the limits of the rates, and it is itself such a limit.
* Every word with frequencies `μ`, of every length `L ≥ 1`, is realizable if and only if `m(μ) ≤ 0`.
* If `m(μ) > 0`, then a word that is not realizable occurs at every admissible length `L ≥ 1`
  above a bound. The bound is chosen before the family `F'`, as in Part C (i). -/
theorem partC_det_pos (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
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
  sorry

/-! ### D. The floor for the recurrence -/

/-- **Part D.** Let `a, b ≥ 1` with `a + b` odd, and `θ(a, b) = j + r_j / (r_j - r_{j+1})` with
`j = ⌊log₂(a + b)⌋`.

* `r_k = log₂(a + √(a² + 4 b 2^k)) - k - 1` for every natural number `k`.
* Every cycle of positive odd integers of `x_{n+1} = odd(a x_n + b x_{n-1} + c)`, for every positive
  odd `c`, has `S / L > θ(a, b)`.
* No larger constant works for all positive odd `c`: for every real `θ' > θ(a, b)` there are a positive
  odd `c` and a cycle for this `c` with `S / L < θ'`. -/
theorem partD_sharp_floor (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)) :
    (∀ k : ℕ, letterRate (HalvingFamily.recurrence a b).matrix (k, 0) =
      Real.logb 2 (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) - k - 1) ∧
    (∀ c : ℕ, Odd c → ∀ (L : ℕ) [NeZero L] (x : Fin L → ℕ), IsCycle a b c x →
      halvingFloor a b < (cycleHalvings a b c x : ℝ) / L) ∧
    ∀ θ' : ℝ, halvingFloor a b < θ' →
      ∃ c : ℕ, Odd c ∧ ∃ (L : ℕ) (_ : NeZero L) (x : Fin L → ℕ), IsCycle a b c x ∧
        (cycleHalvings a b c x : ℝ) / L < θ' := by
  sorry

/-! ### The whole theorem -/

/-- **The whole theorem.** The conjunction of the statements above, each with its own hypotheses:
the cycles `C-` and `C+`, Part A (i), (ii), (iii), the four-letter identity and the exactness of the
sign condition; the link between lap equations and maps, and Part B; Part C (i), (ii); Part D. -/
theorem det_sign_extremal_cyclic_orders_and_halving_maps :
    (∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n),
      (∃ g : Equiv.Perm (Fin n), IsCMinus g) ∧
      ∃ g : Equiv.Perm (Fin n), IsCPlus g ∧
        ∀ k : Fin n, (g k : ℕ) + 1 = if 2 * (k : ℕ) < n then 2 * (k : ℕ) + 1 else 2 * (n - (k : ℕ))) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (g g' : Equiv.Perm (Fin n)) (hg : ∀ i j, Neighbours g i j ↔ Neighbours g' i j),
      (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
      specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g')) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hrank : Monotone fun i => t i / s i) (hdet : M.det < 0)
      (g : Equiv.Perm (Fin n)) (hg : IsCMinus g) (g' : Equiv.Perm (Fin n)),
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
        specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g)) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hrank : Monotone fun i => t i / s i) (hdet : 0 < M.det)
      (g : Equiv.Perm (Fin n)) (hg : IsCPlus g) (g' : Equiv.Perm (Fin n)),
      (cyclicProduct M s t g').trace ≤ (cyclicProduct M s t g).trace ∧
        specRadius (cyclicProduct M s t g') ≤ specRadius (cyclicProduct M s t g)) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (n : ℕ) [NeZero n] (hn : 3 ≤ n) (s t : Fin n → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hdet : M.det = 0) (g g' : Equiv.Perm (Fin n)),
      (cyclicProduct M s t g).trace = (cyclicProduct M s t g').trace ∧
      specRadius (cyclicProduct M s t g) = specRadius (cyclicProduct M s t g')) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (sa ta sb tb : ℝ),
      (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace -
          (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace =
        -M.det * (M 0 1 * M 1 0) * (sa * tb - sb * ta) ^ 2) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j)
      (hoff : 0 < M 0 1 * M 1 0) (sa ta sb tb : ℝ) (hsa : 0 < sa) (hta : 0 < ta) (hsb : 0 < sb) (htb : 0 < tb)
      (hne : ta / sa ≠ tb / sb),
      (0 < M.det →
        (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace <
          (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace ∧
        specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M) <
          specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M)) ∧
      (M.det < 0 →
        (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M).trace <
          (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M).trace ∧
        specRadius (diagMat sa ta * M * diagMat sa ta * M * diagMat sb tb * M * diagMat sb tb * M) <
          specRadius (diagMat sa ta * M * diagMat sb tb * M * diagMat sa ta * M * diagMat sb tb * M)) ∧
      (ta / sa < tb / sb → ∀ g g' : Equiv.Perm (Fin 4), IsCMinus g → IsCPlus g' →
        (0 < M.det →
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace <
            (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace ∧
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g) <
            specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g')) ∧
        (M.det < 0 →
          (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g').trace <
            (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g).trace ∧
          specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g') <
            specRadius (cyclicProduct M ![sa, sa, sb, sb] ![ta, ta, tb, tb] g)))) ∧
    (∀ (a b e d c f : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (L : ℕ) [NeZero L]
      (x y : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (w : Fin L → ℕ × ℕ),
      (∀ i, 2 ^ (w i).1 * x (i + 1) = a * x i + b * y i + c ∧
          2 ^ (w i).2 * y (i + 1) = e * x i + d * y i + f) ↔
        ∀ i, (x (i + 1) = oddPart (a * x i + b * y i + c) ∧
            y (i + 1) = oddPart (e * x i + d * y i + f)) ∧
          (w i).1 = padicValNat 2 (a * x i + b * y i + c) ∧
          (w i).2 = padicValNat 2 (e * x i + d * y i + f)) ∧
    (∀ (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : ℕ) [NeZero L]
      (x : Fin L → ℕ) (hx : ∀ i, Odd (x i)) (w : Fin L → ℕ),
      (∀ i, 2 ^ w i * x (i + 1) = a * x i + b * x (i - 1) + c) ↔
        IsCycle a b c x ∧ ∀ i, w i = padicValNat 2 (a * x i + b * x (i - 1) + c)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (N : ℕ) (hN : Odd N) (L : ℕ) [NeZero L]
      (w : Fin L → ℕ × ℕ) (hw : F.IsLapWord N w),
      ∀ i, F.IsLetter (w i)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L]
      (w : Fin L → ℕ × ℕ) (hw : ∀ i, F.IsLetter (w i)),
      (F.Realizable w ↔ specRadius (wordMatrix F.matrix w) < 1) ∧
      (specRadius (wordMatrix F.matrix w) < 1 ↔
        ((2 : ℝ) ^ totalHalvings w • wordMatrix F.matrix w).trace <
            2 ^ totalHalvings w + F.matrix.det ^ L ∧
          |F.matrix.det| ^ L < 2 ^ totalHalvings w)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
      (l : Fin L → ℕ × ℕ) (hl : ∀ i, F.IsLetter (l i)) (hrank : Monotone fun i => ratio (l i)),
      F.matrix.det ≠ 0 ∧
      (F.matrix.det < 0 → ∀ g : Equiv.Perm (Fin L), IsCMinus g →
        ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g))) ∧
      (0 < F.matrix.det → ∀ g : Equiv.Perm (Fin L), IsCPlus g →
        ((∀ σ : Equiv.Perm (Fin L), F.Realizable (l ∘ σ)) ↔ F.Realizable (l ∘ g)))) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
      (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ)
      (ks : List (ℕ × ℕ)) (hks : IsRanking K ks) (hdet : F.matrix.det < 0),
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
            ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w)) ∧
    (∀ (F : HalvingFamily) (hF : F.IsValid) (K : Finset (ℕ × ℕ))
      (hK : ∀ k ∈ K, F.IsLetter k) (μ : ℕ × ℕ → ℚ) (hμ : IsFrequencyVector K μ)
      (hdet : 0 < F.matrix.det),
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
            ∃ w : Fin L → ℕ × ℕ, HasFrequencies K μ w ∧ ¬ F'.Realizable w)) ∧
    (∀ (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Odd (a + b)),
      (∀ k : ℕ, letterRate (HalvingFamily.recurrence a b).matrix (k, 0) =
        Real.logb 2 (a + √((a : ℝ) ^ 2 + 4 * b * 2 ^ k)) - k - 1) ∧
      (∀ c : ℕ, Odd c → ∀ (L : ℕ) [NeZero L] (x : Fin L → ℕ), IsCycle a b c x →
        halvingFloor a b < (cycleHalvings a b c x : ℝ) / L) ∧
      ∀ θ' : ℝ, halvingFloor a b < θ' →
        ∃ c : ℕ, Odd c ∧ ∃ (L : ℕ) (_ : NeZero L) (x : Fin L → ℕ), IsCycle a b c x ∧
          (cycleHalvings a b c x : ℝ) / L < θ') := by
  sorry

end SignDetDecidesCyclicOrderMaximizesSpectral
