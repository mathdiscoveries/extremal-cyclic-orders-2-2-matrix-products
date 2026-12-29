# The sign of det M decides which cyclic order maximizes the spectral radius of a product of matrices D\_i M, for a nonnegative 2 by 2 matrix M and positive diagonal D\_i (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Order `n` matrices `D_i M` around a circle and multiply them. Here `M` is a fixed 2 by 2 matrix with
nonnegative entries and the `D_i` are diagonal with positive entries. This package proves which cyclic order
makes the trace and the spectral radius of the product largest. The answer depends on the sign of `det M`.
It is then applied to integer maps that divide out powers of 2.

## Setting

`ρ` is the spectral radius, `tr` the trace, and `odd(N)` is `N ≥ 1` divided by the largest power of 2 that
divides it.

- **Part A.** `M` is a real 2 by 2 matrix with nonnegative entries, `n ≥ 3`, and `D_i = diag(s_i, t_i)` with
  all `s_i, t_i > 0`. An arrangement `g` lists `1, …, n` around a circle, and its cyclic product is
  `D_g(1) M D_g(2) M ⋯ D_g(n) M`. Along the cycle `C-` the labels `p < q` are neighbours exactly when
  `p + q = n`, or `p + q = n + 2`, or `(p, q) = (1, n)`, or `n` is even and `(p, q) = (n/2, n/2 + 1)`. Along
  `C+` they are neighbours exactly when `q - p = 2`, or `(p, q) = (1, 2)`, or `(p, q) = (n - 1, n)`. For
  `n = 6` the two cycles are `1, 6, 2, 4, 3, 5` and `1, 3, 5, 6, 4, 2`.
- **(B1)** The map `x' = odd(a x + b y + N c₀)`, `y' = odd(e x + d y + N f₀)` on pairs of positive odd integers,
  with `M = [[a, b], [e, d]]`. The numbers `a, b, e, d, c₀, f₀` are natural, `b, e ≥ 1`, `(a, d) ≠ (0, 0)`,
  `det M` is odd, `c₀` and `f₀` are not both `0`, `c₀ ≡ a + b` and `f₀ ≡ e + d` modulo 2. A letter is a pair
  `(w, v)` of integers `w, v ≥ 1` with the matrix `D = diag(2^-w, 2^-v)`.
- **(B2)** The recurrence `x_(n+1) = odd(a x_n + b x_(n-1) + N)` on positive odd integers, with integers
  `a, b ≥ 1`, `a + b` odd, and `M = [[a, b], [1, 0]]`. A letter is an integer `w ≥ 1` with the matrix
  `D = diag(2^-w, 1)`.
- **Words.** A closed lap of length `L ≥ 1` is a sequence of states, indexed modulo `L`, in which the map sends
  each state to the next one. Its halving word lists the numbers of halvings. A word of letters is
  *realizable* if it is the halving word of a closed lap for some positive odd `N`, which may depend on the
  word. The product of the word `l_1, …, l_L` is `P = D_(l_L) M ⋯ D_(l_1) M`, `S` is its total number of
  halvings, and `t/s` is the ratio of the diagonal entries of the matrix of a letter.
- **Part C.** `K` is a finite set of letters of a family (B1) or (B2) and `μ` a rational frequency vector on `K`
  with all `μ_k > 0` and total `1`. The rate of a word is `rate(w) = (1/L) log₂ ρ(P)`. The number `m(μ)` is the
  mean of `log₂ ρ(D_k M)` with weights `μ_k`. The number `M(μ)` is the integral over `u` in `[0, 1]` of
  `(1/2) log₂ ρ(D_q(u) M D_q(1-u) M)`, where `q` is the quantile function of `μ` for an order of `K` by `t/s`.
  A length `L` is admissible if every `L μ_k` is an integer.

## Scope and Verified Claims

The package proves **16 of 16** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. No theorem assumes a cited result or an open problem. There
is no `sorry` outside `Challenge.lean` and no `native_decide`. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

1. `extremal_cycles_exist`. For every n ≥ 3 some arrangement of n indices runs along the cycle C-,
   and the arrangement 1, 3, 5, …, 6, 4, 2 runs along the cycle C+.
2. `cycle_determines_product`. Under the setting of Part A, if two arrangements have the same pairs
   of neighbours, their cyclic products have the same trace and the same spectral radius.
3. `partA_det_neg`. Under the setting of Part A, let t\_i/s\_i be nondecreasing in i and det M < 0.
   Then no arrangement gives a larger trace or a larger spectral radius than an arrangement along
   C-.
4. `partA_det_pos`. Under the setting of Part A, let t\_i/s\_i be nondecreasing in i and det M > 0.
   Then no arrangement gives a larger trace or a larger spectral radius than an arrangement along
   C+.
5. `partA_det_zero`. Under the setting of Part A, if det M = 0, trace and spectral radius of the
   cyclic product do not depend on the arrangement.
6. `four_letter_identity`. For every real M = [[α, β], [γ, δ]] and all real s\_a, t\_a, s\_b, t\_b,
   with D\_a = diag(s\_a, t\_a) and D\_b = diag(s\_b, t\_b): tr(D\_a M D\_b M D\_a M D\_b M) -
   tr(D\_a M D\_a M D\_b M D\_b M) = -det(M) β γ (s\_a t\_b - s\_b t\_a)².
7. `sign_condition_exact`. Let M = [[α, β], [γ, δ]] have nonnegative entries with β γ > 0, let s\_a,
   t\_a, s\_b, t\_b be positive and t\_a/s\_a ≠ t\_b/s\_b. The word a, b, a, b has a strictly
   smaller trace and spectral radius than a, a, b, b if det M > 0, and strictly larger ones if det M
   < 0. If t\_a/s\_a < t\_b/s\_b, then for the four matrices D\_a, D\_a, D\_b, D\_b the cycle C- is
   strictly worse than C+ if det M > 0, and C+ is strictly worse than C- if det M < 0.
8. `coupled_lap_iff_map`. Let a, b, e, d, c, f be natural numbers with b, e ≥ 1, and let x\_i, y\_i
   be odd natural numbers indexed modulo L ≥ 1. The lap equations 2^(w\_i) x\_(i+1) = a x\_i + b
   y\_i + c and 2^(v\_i) y\_(i+1) = e x\_i + d y\_i + f hold for all i if and only if the map (x, y)
   ↦ (odd(a x + b y + c), odd(e x + d y + f)) sends each state to the next one and w\_i, v\_i are
   the exponents of 2 that it divides out.
9. `recurrence_lap_iff_cycle`. Let a, b ≥ 1 and c ≥ 0 be integers, and let x\_i be odd natural
   numbers indexed modulo L ≥ 1. The lap equations 2^(w\_i) x\_(i+1) = a x\_i + b x\_(i-1) + c hold
   for all i if and only if x is a cycle of x\_(n+1) = odd(a x\_n + b x\_(n-1) + c) and each w\_i is
   the exponent of 2 divided out at step i.
10. `lap_word_letters`. For a family (B1) or (B2) as in the setting, for every positive odd N, the
    halving word of a closed lap of length L ≥ 1 for the base offsets multiplied by N uses only
    letters of the family.
11. `partB_realizable_iff`. For a family (B1) or (B2) as in the setting, let w be a word of L ≥ 1
    letters with product P, total number S of halvings and Q = 2^S P. The word is realizable if and
    only if ρ(P) < 1, and this holds if and only if both tr Q < 2^S + (det M)^L and abs(det M)^L <
    2^S.
12. `partB_one_ordering`. For a family (B1) or (B2) as in the setting, for L ≥ 3 letters,
    repetitions allowed, numbered with t/s nondecreasing: det M ≠ 0; if det M < 0, every ordering is
    realizable if and only if the ordering along C- is; if det M > 0, every ordering is realizable
    if and only if the ordering along C+ is.
13. `partC_det_neg`. For a family (B1) or (B2) as in the setting, let `K` and `μ` be as in the
    setting. Let det M < 0. Every word w of length L ≥ 1 with frequencies exactly μ has m(μ) ≤
    rate(w) ≤ M(μ), and the left inequality is strict if and only if two letters of w have different
    t/s. The set of limits of rate(w) as L → ∞ is [m(μ), M(μ)]. No such word is realizable if m(μ) ≥
    0, and every such word is if M(μ) ≤ 0. If m(μ) < 0 < M(μ), both kinds occur at every admissible
    length above a bound that depends only on M, K and μ.
14. `partC_det_pos`. For a family (B1) or (B2) as in the setting, let `K` and `μ` be as in the
    setting. Let det M > 0. Every word w of length L ≥ 1 with frequencies exactly μ has rate(w) ≤
    m(μ), strictly if and only if two letters of w have different t/s. The number m(μ) is the
    supremum of the limits of the rates and is itself such a limit. Every such word, of every
    length, is realizable if and only if m(μ) ≤ 0. If m(μ) > 0, words that are not realizable occur
    at every admissible length above a bound that depends only on M, K and μ.
15. `partD_sharp_floor`. Let a, b ≥ 1 with a + b odd, j = ⌊log₂(a + b)⌋, r\_k = log₂ ρ(diag(2^-k, 1)
    [[a, b], [1, 0]]) and θ(a, b) = j + r\_j/(r\_j - r\_(j+1)). Then r\_k = log₂(a + √(a² + 4 b
    2^k)) - k - 1 for every natural number k. Every cycle of positive odd integers of x\_(n+1) =
    odd(a x\_n + b x\_(n-1) + c), for every positive odd c, has S/L > θ(a, b), where L is its length
    and S its total number of halvings. For every real θ' > θ(a, b) some positive odd c has a cycle
    with S/L < θ'.
16. `det_sign_extremal_cyclic_orders_and_halving_maps`. The conjunction of the 15 statements above,
    each with its own hypotheses.

Nothing is claimed about the minimum over cyclic orders, about cyclic products of larger matrices, or about
classifying realizable words for a prescribed multiplier `N`.

## How the proof goes

- *Part A.* A limit and a change of basis reduce the claim to symmetric matrices with positive entries. For
  these the logarithm of the spectral radius is the maximum, over one number in `(0, 1)` for each factor, of
  a sum of terms for pairs of neighbours and of terms for single factors. The term for two neighbours
  satisfies a four-point inequality whose direction is the sign of `det M`. Reversing
  segments of a cycle then leads to `C-` or `C+`.
- *Part B.* The lap equations are linear. Modulo 2 they have only the solution in which all unknowns are odd, so
  an odd multiple of the offsets has a solution in odd integers. It is positive exactly when `ρ(P) < 1`.
- *Part C.* The two bounds come from the four-point inequality and from a related identity for one letter.
  At each admissible length `L ≥ 1`, grouping equal letters gives an ordering with `ln ρ(P)` within a constant
  of `L ln(2) m(μ)`. For `det M < 0`, grouping opposite pairs gives an ordering with `ln ρ(P)` within a constant
  of `L ln(2) M(μ)`, and exchanging two letters at a time gives, for every `x` in `[m(μ), M(μ)]`, an ordering with
  `ln ρ(P)` within a constant of `L ln(2) x`. The constants do not depend on `L`, so every such `x` is a limit of
  rates.
- *Part D.* The numbers `r_k` are convex in `k`, so they lie on or above the line through `r_j` and `r_(j+1)`. The lower
  bound of Part C gives the floor, and words with the two letters `j` and `j + 1` show that it is sharp.

`sources/lean-proof.md` compares the Lean proof with the written proof step by step.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements, their proofs taken from the library, and
  the configuration for the comparator.
- The folder `SignDetDecidesCyclicOrderMaximizesSpectral` with the modules:
  - `Defs.lean`: the definitions, the same as in `Challenge.lean`.
  - `Basic.lean`: the formula for the spectral radius of a nonnegative 2 by 2 matrix.
  - `Perron.lean`: dependence of the spectral radius on trace and determinant, and positive
    eigenvectors.
  - `OneLetter.lean`: comparison of a product with the spectral radii of its factors `D_i M`.
  - `Potential.lean`: the variational formula and the four-point inequality, for matrices with
    positive entries.
  - `Cycles.lean`: the cycles `C-` and `C+`, and sums over the neighbours of a cycle.
  - `PartA.lean`: Part A.
  - `Laps.lean`: closed laps, and the first equivalence of Part B.
  - `PartB.lean`: the rest of Part B.
  - `Rates.lean`: bounds for the logarithm of the spectral radius of a cyclic product.
  - `Blocks.lean`: grouping equal factors, and exchanging two letters of a word.
  - `Quantile.lean`: the number `M(μ)` as a sum over opposite pairs of letters.
  - `PartC.lean`: Part C.
  - `PartD.lean`: Part D.
  - `Supplement.lean`: side statements of the written proof, not used by the compared theorems.
  - `Main.lean`: the 16 compared theorems.
  - `Sanity.lean`: witnesses for the hypotheses and tests of the definitions (89 theorems).
  - `Verify.lean`: requests 322 axiom reports. The paper counts 315 replayed declarations.
    The seven other reports cover the projections Near.lower, Near.nonneg, Near.upper,
    Ty.diag, Ty.nonneg, Ty.off01 and Ty.off10.
    The receipt counts 14 required witnesses of satisfiable hypotheses. The paper also
    counts the binder check for four_letter_identity, whose five arguments have no
    hypotheses. This gives 15 binder checks plus three separate sanity checks.

## Prior Work and Antecedents

- **D. Z. Du and F. K. Hwang** (1986), *Optimal Consecutive-2-Out-of-n Systems*
  (`https://doi.org/10.1287/moor.11.1.187`). The abstract states that the cycle conjecture is
  proved: for a cycle of n items that fails if and only if two consecutive items fail, one explicit
  order minimizes the probability of failure. In our notation that is the cycle C- for the matrix
  [[1, 1], [1, 0]]. The theorem partA\_det\_neg proves this maximality for every nonnegative matrix
  with negative determinant, by another argument. The translation into failure probabilities is not
  formalized. Only the abstract was read.
- **Piotr Laskawiec** (2025), *Partial classification of spectrum maximizing products for pairs of
  2×2 matrices* (`https://arxiv.org/abs/2406.16680`). The proof of Corollary 5.4 shows that every
  product of a factors A and b factors B, with a, b ≥ 1, has spectral radius below ρ(A)^a ρ(B)^b for
  real diagonalizable A, B with nonzero traces and det(AB - BA) > 0. The condition on the traces is
  added here, since A = diag(1, -1) and B = [[0, 1], [1, 0]] give equality for the product AB. Lemma
  5.1 there, on which the proof rests, fails as printed when the largest singular value of a factor
  repeats. Row C5 of the search log (`sources/litsearch.md`) quotes the lemma as printed. For two
  letters with different t/s the upper bound in partC\_det\_pos is this inequality for the matrices
  A = D\_k M and B = D\_l M, and it is proved here by another argument. For real 2 by 2 matrices
  Theorem 2.2 there gives tr(ABAB) - tr(AABB) = -det(AB - BA). The theorem four\_letter\_identity
  evaluates this for A = D\_a M and B = D\_b M. The classification of spectrum maximizing products
  is not formalized. Also published as doi:10.1016/j.laa.2025.04.014.
- **Fred Supnick** (1957), *Extreme Hamiltonian lines* (`https://doi.org/10.2307/1970124`).
  Supnick's fixed-tour theorem: for a symmetric Monge cost matrix one tour, here C+, has the least
  cost. The supporting lemma sum\_le\_of\_isCPlus is this theorem for n ≥ 3 with costs of the
  opposite sign, and is proved here by reversing segments. We did not read the original. We use
  the statement as quoted in Çela, Deineko and Woeginger, Theorem 2.1, and as quoted in Liang,
  Theorem 3.1.
- **Haiyang Yu** (2018), *Circular rearrangement inequality*
  (`https://doi.org/10.7153/jmi-2018-12-48`). Theorems 1 and 2: for n ≥ 3 real numbers a\_1 ≥ … ≥
  a\_n the sum of the products of neighbours on a cycle is largest at C+ and smallest at C-. The
  increasing order gives the same two cycles. For a monotone list a they are the cases c(i, j) =
  a\_i a\_j of the supporting lemma sum\_le\_of\_isCPlus and c(i, j) = -a\_i a\_j of
  sum\_le\_of\_isCMinus, which are proved here by another argument. The product case is not stated
  separately in Lean.
- **Gabriel Raposo** (2026), *Circular Rearrangement Inequality and Optimal Cyclic Birth and Death
  Chains* (`https://arxiv.org/abs/2609.11774`). Theorem 1.5: for positive numbers x\_1 ≤ … ≤ x\_n the
  sum of the products of k consecutive terms on a cycle is largest at the greedy order. For k = 2 and n ≥ 3
  this is the case c(i, j) = x\_i x\_j of the supporting lemma sum\_le\_of\_isCPlus, proved here by
  another argument. Other values of k and the birth and death chains are not formalized.
- **Xing Liang** (2026), *Variational Principles and Rearrangement Inequalities for asymmetric
  Operators on Periodic Lattices* (`https://arxiv.org/abs/2608.11986`). Uses Supnick's theorem to
  show that one order of a periodic potential maximizes a principal eigenvalue of an operator on a
  cycle. It treats N by N matrices, not products of 2 by 2 matrices. Theorem 3.1 states Supnick's
  shortest-tour theorem for symmetric Monge costs. For n ≥ 3, `sum_le_of_isCPlus` proves its
  sign-reversed form by segment reversals for use in `partA_det_pos`.
- **Alessandro De Luca and Luca Q. Zamboni** (2021), *On the extremal values of the cyclic
  continuants of Motzkin and Straus* (`https://arxiv.org/abs/2108.11313`). Extremal cyclic
  arrangements for regular cyclic continuants with digits at least 2, a neighbouring question on
  products of 2 by 2 matrices in which one entry varies. Row C3 of the search log
  (`sources/litsearch.md`) quotes Proposition 3.9 without its condition on the alphabet A. The
  digits there are at least 2.
- **Vladimir G. Deineko and Gerhard J. Woeginger** (2001), *A comment on consecutive-2-out-of-n
  systems* (`https://zbmath.org/1656608`). Argues that the result of Du and Hwang is a special case
  of Supnick's theorem. Corominas (2002) reports a flaw in the argument. Only the abstract was read.
- **Albert Corominas** (2002), *A remark about “A comment on consecutive-2-out-of-n systems”*
  (`https://doi.org/10.1016/S0167-6377(02)00105-0`). Reports a flaw in the argument of Deineko and
  Woeginger. Only the abstract was read.
- **Shoshana Abramovich** (1967), *The increase of sums and products dependent on (y\_1, …, y\_n) by
  rearrangement of this set* (`https://doi.org/10.1007/BF02771104`). Conditions under which cyclic
  sums and products of a function of neighbours are largest at the circular symmetrical order. Only
  the abstract was read.
- **G. Ramharter** (1983), *Extremal values of continuants*
  (`https://doi.org/10.1090/S0002-9939-1983-0712621-7`). Extremal arrangements for continuants, a
  neighbouring question. Only the abstract was read.
- **Corrado Böhm and Giovanna Sontacchi** (1978), *On the existence of cycles of given length in
  integer sequences like x\_{n+1} = x\_n/2 if x\_n even, and x\_{n+1} = 3x\_n + 1 otherwise* (Atti
  Accad. Naz. Lincei Rend. 64 (1978), 260–264). Integer cycles of the 3x+1 map. The original was not
  opened; the account is that of Lagarias (1990).
- **Jeffrey C. Lagarias** (1990), *The set of rational cycles for the 3x+1 problem*
  (`https://doi.org/10.4064/aa-56-1-33-53`). For every pattern of n parities exactly one rational
  number x with odd denominator has this pattern under the 3x+1 map T and satisfies T^n(x) = x. The
  least period may divide n. This is a one-variable analogue of the question which halving words
  occur.
- **John L. Simons** (2022), *Cycles of higher-order Collatz sequences*
  (`https://doi.org/10.7546/nntdm.2022.28.1.48-63`). Existence of 1-cycles for one second-order
  recurrence of Collatz type that divides by 2 one step at a time.
- **Dean Clark** (1995), *Second order difference equations related to the Collatz 3n+1 conjecture*
  (`https://doi.org/10.1080/10236199508808008`). Limits of solutions of second-order difference
  equations of Collatz type. Only the zbMATH review was read.
- **Shigeki Akiyama and Bill Mance** (2026), *Discretized rotation with fixed initial points*
  (https://arxiv.org/abs/2507.12654v4). For lambda = -a the map (x, y) ↦ (y, -x - floor(lambda y)) gives Clark’s ceiling recurrence. Periodicity for every integer pair and every -2 < lambda < 2 is stated as a conjecture.
- **Dean Clark** (2006), *Periodic solutions of arbitrary length in a simple integer iteration*
  (`https://doi.org/10.1155/ADE/2006/35847`). Clark’s abstract claims that for real a with |a| < 2 and a outside {0, 1, -1},
  every integer solution of y_(n+1) = ceil(a y_n) - y_(n-1) is periodic. Only the abstract was read.
- **Eranda Çela, Vladimir G. Deineko and Gerhard J. Woeginger** (2016), *The multi-stripe travelling
  salesman problem* (`https://arxiv.org/abs/1609.09796`). Theorem 2.1 states Supnick's
  shortest-tour theorem for symmetric Monge costs. It treats sums over neighbours and no
  matrix products. For n ≥ 3, `sum_le_of_isCPlus` proves its sign-reversed form by segment
  reversals for use in `partA_det_pos`.
- **Victor Kozyakin** (2014), *Matrix products with constraints on the sliding block relative
  frequencies of different factors* (`https://arxiv.org/abs/1403.5050`). A Berger-Wang formula for
  products whose factors have frequencies within given bounds in every block of a fixed length. It
  holds in every dimension and does not evaluate the growth rate.
- **Victor Kozyakin** (2021), *Non-Sturmian sequences of matrices providing the maximum growth rate
  of matrix products* (`https://arxiv.org/abs/2112.00391`). Numerical evidence that for some
  pairs of 2 by 2 matrices similar to rotations the products of largest growth have index sequences
  that are not Sturmian. The abstract says that this part rests on numerical modeling, is not
  mathematically rigorous and should be read as a set of questions. The frequencies of the factors
  are free there. Only the abstract was read.
- **Rainer E. Burkard, Vladimir G. Deineko, René van Dal, Jack A. A. van der Veen and Gerhard J.
  Woeginger** (1998), *Well-Solvable Special Cases of the Traveling Salesman Problem: A Survey*
  (`https://doi.org/10.1137/S0036144596297514`). A survey of travelling salesman problems with
  special costs. Only the abstract was read.
- **R. Friedberg and J. M. Luttinger**, *Rearrangement inequality on a circular domain*
  (`https://doi.org/10.2172/4446751`). An integral rearrangement inequality for functions on a
  circular domain. It rearranges the functions at the sites and keeps the order of the sites.
- **Tyler B. Hughes** (2026), *Even-Length Cycles Through Length 36 and Per-Length Finiteness for a
  Second-Order Collatz Map* (`https://doi.org/10.5281/zenodo.25338131`). An earlier article of the
  same project on x\_(n+1) = odd(2 x\_n + x\_(n-1) + c) for c = 1 and c = -1. For c = 1 it proves
  2^S > 3^L, that is S/L > log\_2 3, for every cycle of positive odd integers, where L is the length
  and S the total number of halvings. The theorem partD\_sharp\_floor strengthens and extends this
  bound. For all integers a, b ≥ 1 with a + b odd and every positive odd c, every cycle of positive
  odd integers of x\_(n+1) = odd(a x\_n + b x\_(n-1) + c) has S/L > θ(a, b), and no larger constant
  works for all positive odd c. For a = 2 and b = 1 the bound is θ(2, 1) > 1.5954, while log\_2 3 >
  1.5849 (both rounded down). This numerical comparison is not formalized.

### Corrections to the saved sources

The search log in `sources/litsearch.md` is kept as it was written. These passages need a correction.

- **Search log, Restatement B.** It states the bounds for the rates, and their limits, for every
  finite alphabet of nonnegative matrices D\_k M. For det M > 0 that is too general. Take M = I and
  equal frequencies of diag(1/2, 1/4) and diag(1/4, 1/2). The mean m(μ) of the one-letter rates is
  -1, but every word of length 2n with these frequencies has the product 8^(-n) I and the rate -3/2.
  The theorems partC\_det\_neg and partC\_det\_pos assume a family (B1) or (B2), in which both
  off-diagonal entries of M are positive. Nothing is claimed for other alphabets. In (B1) the two
  base offsets have the same odd multiplier N.
- **Search log, rows C3 and C5.** Row C3 omits that the digits in Proposition 3.9 of De Luca and
  Zamboni are at least 2. Row C5 quotes Lemma 5.1 of Laskawiec as printed, and the lemma fails when
  the largest singular value of a factor repeats.
- **Search log, row C10.** It quotes Theorems 1 and 2 of Yu without the hypothesis that the numbers
  are listed in decreasing order.
- **Search log, “Not searched”.** The list names C15, the article of Clark from 1995, among the works
  read in their official abstracts. What was read is the zbMATH review.

A related package by the same author, on `x_(n+1) = odd(2 x_n + x_(n-1) + c)` for `c = 1` and `c = -1`, is
[*Even-Length Cycles Through Length 36 and Per-Length Finiteness for a Second-Order Collatz
Map*](https://mathdiscoveries.org/results/c04-loops-of-every-even-length). No code is shared.

## Verification

```sh
lake exe cache get
lake build SignDetDecidesCyclicOrderMaximizesSpectral Solution
lake env lean SignDetDecidesCyclicOrderMaximizesSpectral/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/extremal-cyclic-orders-2-2-matrix-products

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
