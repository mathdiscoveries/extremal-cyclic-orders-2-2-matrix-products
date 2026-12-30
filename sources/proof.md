# The sign of det M decides the extremal cyclic order of products D_i M, with consequences for coupled halving maps

> This package omits the external script described here.

This document proves the statement below in full. Sections 0 to 4 are
general tools and Sections 5 to 8 prove Parts A to D. Everything is proved
here except standard facts of calculus and linear algebra, which are named
where they are used (implicit function theorem, fundamental theorem of
calculus, mean value theorem, adjugate formula, tr(XY) = tr(YX),
multiplicativity of det). No step depends on a computation.

## Statement

> Order a finite list of matrices D_i M around a circle, where M is a fixed nonnegative 2 by 2 matrix and the D_i are positive diagonal matrices. The statement asks which cyclic order makes the product largest, and applies the answer to integer maps that divide out powers of 2.
>
> General conventions. diag(s,t) is the 2 by 2 diagonal matrix with entries s,t. For a square matrix X, rho(X) is its spectral radius (the largest absolute value of an eigenvalue), tr X its trace and det X its determinant. I is the identity matrix and log_2 the logarithm to base 2. For a positive integer N, odd(N) is N divided by the largest power of 2 dividing N. A cyclic arrangement g of 1..n lists each of 1..n once around a circle, g(1),...,g(n), with g(n) next to g(1). It is identified with its rotations and its reversal, so it is a Hamiltonian cycle on 1..n, given by its pairs of neighbours. For n = 6 the two cycles named in the statement are C- = 1,6,2,4,3,5 and C+ = 1,3,5,6,4,2. "Maximal at a cycle" means that no other cyclic arrangement gives a larger value; other arrangements may tie. In the four-letter identity, Z(a,b,a,b) is the trace of D_a M D_b M D_a M D_b M and Z(a,a,b,b) is the trace of D_a M D_a M D_b M D_b M, with D_a = diag(s_a,t_a) and D_b = diag(s_b,t_b), all four entries positive.
>
> Closed laps. Fix one of the maps B1 or B2 of the statement with its integer coefficients and its offsets (c and f in B1, c in B2). A closed lap of length L >= 1 is a sequence of states indexed by i modulo L in which the map sends state i to state i+1. Its length need not be its least period. In B1 the state is a pair (x_i,y_i) of positive odd integers and the lap equations are 2^{w_i} x_{i+1} = a x_i + b y_i + c and 2^{v_i} y_{i+1} = e x_i + d y_i + f. In B2 the x_i are positive odd integers, the state is (x_i,x_{i-1}), and the equations are 2^{w_i} x_{i+1} = a x_i + b x_{i-1} + c. The halving word of the lap is the sequence of letters (w_i,v_i) in B1, or w_i in B2, for i = 1,...,L. The total number of halvings S is the sum of all w_i + v_i in B1 and the sum of all w_i in B2. The base offsets are the integers c0 and f0 in B1 and c0 = 1 in B2; the actual offsets are c = N c0 and f = N f0 in B1 and c = N in B2, where N is a positive odd integer that may depend on the word. For a word l_1,...,l_L the product in time order from right to left is P = D_{l_L} M ... D_{l_2} M D_{l_1} M, and P(w) denotes this matrix for the word w. An ordering of a multiset of letters is a word that uses each letter with its multiplicity. The ordering C- or C+ is the cyclic word obtained by numbering the L letters 1..L with t/s nondecreasing and placing them along that cycle with n = L.
>
> Ranking, frequencies and rates. The ratio t/s of a letter is the ratio of the second to the first diagonal entry of its matrix D: 2^{w-v} for (w,v) in B1 and 2^w in B2. Ties in the ranking are broken arbitrarily. In the part on long words, K is a finite nonempty set of letters, mu gives each k in K a positive rational weight mu_k with total 1, D_k is the diagonal matrix of the letter k, and k,l range over K. The quantile function q(u), for 0 < u <= 1, is the first letter, in the order by t/s, at which the cumulative weight reaches u. The integrand h(q(u),q(1-u)) is a step function, so M(mu) is a finite sum. M(mu), always written with its argument, is a real number, while M alone is the matrix. In the part on long words every word has length L >= 1 (the empty word is left out), and an integer L >= 1 is admissible if every L mu_k is an integer. "Frequencies exactly mu" means that each letter k occurs L mu_k times. A limit of rate(w) as L -> infinity is a real number to which rate(w_i) converges for some sequence of words w_i with frequencies exactly mu and lengths tending to infinity. "At every large admissible L" means at every admissible L above a bound that depends only on M, K and mu.
>
> The last part concerns B2 only. There r_k = log_2 rho(D_k M) for the letter k, that is, r_k = log_2(a + sqrt(a^2 + 4b 2^k)) - k - 1, and j is the integer part of log_2(a+b). A cycle of the recurrence is a closed lap for the given c, L is its length and S its total number of halvings.
>
> PART A (the sign of one determinant decides the extremal order). Let M = [[alpha,beta],[gamma,delta]] be any real matrix with nonnegative entries, let n >= 3, and let D_i = diag(s_i,t_i), i = 1..n, have positive entries and be numbered so that t_1/s_1 <= ... <= t_n/s_n. For a cyclic arrangement g of 1..n put R(g) = rho(D_{g(1)} M D_{g(2)} M ... D_{g(n)} M), and let Z(g) be the trace of the same product.
> (i) If det M < 0, then R and Z are both maximal at the cycle C- in which i < j are neighbours exactly when i+j = n, or i+j = n+2, or {i,j} = {1,n}, or (n even) {i,j} = {n/2,n/2+1}.
> (ii) If det M > 0, then R and Z are both maximal at the cycle C+ = 1,3,5,...,6,4,2, in which i < j are neighbours exactly when j-i = 2, or {i,j} = {1,2}, or {i,j} = {n-1,n}.
> (iii) If det M = 0, then R and Z do not depend on g.
> The sign condition is exact. For two matrices D_a, D_b, each used twice, Z(a,b,a,b) - Z(a,a,b,b) = -det(M) beta gamma (s_a t_b - s_b t_a)^2. So when beta gamma > 0 and t_a/s_a != t_b/s_b, each of the two orders fails strictly on the other side of det M = 0.
>
> PART B (coupled halving maps and the second-order recurrence). Consider two families.
> (B1) x' = odd(a x + b y + c), y' = odd(e x + d y + f) on pairs of positive odd integers, where M = [[a,b],[e,d]] has nonnegative integer entries, b,e >= 1, (a,d) != (0,0) and det M is odd. A letter is a pair (w,v) of positive integers, the numbers of halvings in the two coordinates, and D_(w,v) = diag(2^-w,2^-v).
> (B2) x_{n+1} = odd(a x_n + b x_{n-1} + c), where a,b >= 1 and a+b is odd, with M = [[a,b],[1,0]], letters w >= 1 and D_w = diag(2^-w,1).
> In B1 fix integers c0,f0 >= 0, not both 0, with c0 = a+b and f0 = e+d mod 2. In B2 take c0 = 1. Call a finite word of letters realizable if it is the halving word of a closed lap of positive odd integers for the offsets N c0 (and N f0 in B1), for some positive odd N. For a word of length L >= 1 let P be the product, in time order from right to left, of the matrices D_letter M. Let S be the total number of halvings and Q = 2^S P. Then the word is realizable if and only if rho(P) < 1, and this holds if and only if both tr Q < 2^S + (det M)^L and |det M|^L < 2^S. Hence, for a multiset of L >= 3 letters ranked by t/s, every ordering is realizable if and only if one ordering is: the ordering C- if det M < 0, and the ordering C+ if det M > 0.
>
> PART C (long words). In either family let K be a finite set of letters and mu a rational probability vector on K with all mu_k > 0. Put r_k = log_2 rho(D_k M), h(k,l) = (1/2) log_2 rho(D_k M D_l M) and m(mu) = sum_k mu_k r_k. Let q be the quantile function of mu for the order by t/s, and M(mu) = integral_0^1 h(q(u),q(1-u)) du. For a word w of length L >= 1 with letter frequencies exactly mu, write rate(w) = (1/L) log_2 rho(P(w)).
> (i) If det M < 0, then m(mu) <= rate(w) <= M(mu), the left inequality is strict unless all letters of w have the same t/s, and the set of limits of rate(w) as L -> infinity is exactly [m(mu),M(mu)]. So no such word is realizable if m(mu) >= 0, every such word of length L >= 1 is realizable if M(mu) <= 0, and if m(mu) < 0 < M(mu) both kinds occur at every large admissible L.
> (ii) If det M > 0, then rate(w) <= m(mu), strictly unless all letters of w have the same t/s, and m(mu) is the supremum of the limits of the rates. So every word with frequencies mu, of every length L >= 1, is realizable if and only if m(mu) <= 0. If m(mu) > 0, unrealizable words occur at every large admissible L.
>
> PART D (sharp floor in B2). Let j = floor(log_2(a+b)) and theta(a,b) = j + r_j/(r_j - r_{j+1}). Every cycle of positive odd integers of x_{n+1} = odd(a x_n + b x_{n-1} + c), for every positive odd c, has S/L > theta(a,b), and no larger constant works for all positive odd c.

## Outline

1. The logarithm of the spectral radius of a cyclic product is a maximum
   over p in [0,1]^n of a sum of an edge term E(p_k,p_(k+1)) and terms
   linear in p_k (Section 2).
2. The mixed second derivative of E has the sign of det M (Section 3).
3. So for a fixed sorted list of values p the edge sum is an assignment
   problem on Hamiltonian cycles with a four-index inequality, solved by C-
   or C+ (Section 4). The linear terms are largest when p is sorted like
   t/s, which C- and C+ allow at the same time (Section 5).
4. A lap of the integer maps is a linear system with odd determinant, so
   its solvability in positive odd integers is a spectral condition
   (Section 6).
5. The same edge term gives the bounds for long words (Section 7) and,
   with convexity of k -> r_k, the floor for the recurrence (Section 8).

## 0. Conventions and elementary facts

The matrices in the cyclic products are real 2 by 2. The coefficient matrices in Section 6 may be larger. The two indices ("states") are 1 and 2. For
a diagonal matrix D = diag(s,t) write D(1) = s, D(2) = t and
tau(D) = ln(t/s). Inequalities between matrices or vectors are entrywise.
rho is the spectral radius, tr the trace, ln the natural logarithm and
log_2 = ln / ln 2. For a matrix X write max(X) and min(X) for its largest
and smallest entry. "Nonnegative" means all entries >= 0, "positive" all
entries > 0. Indices of cyclic objects are read modulo their length.
Some letters are reused with a local meaning that is stated where it
changes (for instance K is floor(n/2) inside Lemma 4.1 and the set of
letters in Section 7). M(mu), always written with its argument, is the
number of Part C, and M alone is the matrix.

**Fact 0.1 (spectral radius of a nonnegative matrix).** Let X >= 0, with
T = tr X and Delta = det X. Then T^2 - 4 Delta =
(X11 - X22)^2 + 4 X12 X21 >= 0, the eigenvalues are the real numbers
lambda+ = (T + sqrt(T^2 - 4 Delta))/2 and lambda- = T - lambda+, and
rho(X) = lambda+. Moreover

    rho(X) >= max(X11, X22),      2 min(X) <= rho(X) <= 2 max(X).

*Proof.* The characteristic polynomial is lambda^2 - T lambda + Delta.
Since T >= 0 we have lambda+ >= |lambda-|. Next,
sqrt(u^2 + v^2) >= |u| gives lambda+ >= (T + |X11 - X22|)/2 =
max(X11,X22), and sqrt(u^2+v^2) >= |v| gives
lambda+ >= T/2 + sqrt(X12 X21) >= 2 min(X). Finally
sqrt(u^2+v^2) <= |u| + |v| gives
lambda+ <= max(X11,X22) + sqrt(X12 X21) <= 2 max(X). QED

**Fact 0.2 (Perron vectors).** Let X >= 0 with X12 > 0 and X21 > 0, and
lambda = rho(X). Then lambda > max(X11, X22), in particular lambda > 0;
u = (X12, lambda - X11)^T is a positive column vector with X u = lambda u;
and l = (X21, lambda - X11) is a positive row vector with l X = lambda l.

*Proof.* lambda is a root of the characteristic polynomial, so
(lambda - X11)(lambda - X22) = X12 X21 > 0. Both factors are >= 0 by Fact
0.1, so both are > 0. Then (Xu)_1 = X11 X12 + X12 (lambda - X11) =
lambda X12 and (Xu)_2 = X21 X12 + X22 (lambda - X11) =
(lambda - X11)(lambda - X22) + X22 (lambda - X11) = lambda (lambda - X11).
The computation for l is the same with X12 and X21 exchanged. QED

**Definition 0.3 (type).** Fix a nonnegative matrix M0 with
M0_12 > 0, M0_21 > 0 and (M0_11, M0_22) != (0,0). A matrix N is *of the
type of M0* if N >= 0 and N_ij > 0 exactly when (M0)_ij > 0. If D is a
positive diagonal matrix then D M0 is of the type of M0.

**Fact 0.4.** A product of two matrices of the type of M0 is positive. A
product of any number (>= 0) of matrices of the type of M0 has no zero row
and no zero column. A product of at least two matrices of the type of M0
is positive.

*Proof.* Let N, N' be of the type of M0. Then
(NN')_11 >= N12 N'21 > 0 and (NN')_22 >= N21 N'12 > 0. Also
(NN')_12 = N11 N'12 + N12 N'22 and (NN')_21 = N21 N'11 + N22 N'21, and
one of N11 > 0 (hence N'11 > 0) or N22 > 0 (hence N'22 > 0) holds, so both
are > 0. A matrix of the type of M0 has no zero row and no zero column
(its off-diagonal entries are positive), nonnegative matrices without
zero rows are closed under products, and likewise for columns. A positive
matrix times a nonnegative matrix without zero column is positive, and
similarly on the other side, which gives the last claim by induction.
QED

**Fact 0.5 (Gibbs inequality).** Let pi and omega be probability vectors
on a finite set with omega(x) > 0 whenever pi(x) > 0. Then
sum_x pi(x) ln(pi(x)/omega(x)) >= 0 (terms with pi(x) = 0 are 0), with
equality if and only if pi = omega.

*Proof.* ln y <= y - 1 with equality only at y = 1. So
sum_{pi(x)>0} pi(x) ln(omega(x)/pi(x)) <= sum_{pi(x)>0} (omega(x) - pi(x))
<= 1 - 1 = 0. Equality forces omega(x) = pi(x) wherever pi(x) > 0, and
then omega = pi because both sum to 1. QED

**Fact 0.6 (rearrangement).** Let tau_1 <= ... <= tau_n and
v_1 <= ... <= v_n be real and let sigma be a permutation of 1..n. Then
sum_i tau_sigma(i) v_i <= sum_i tau_i v_i.

*Proof.* If sigma is not the identity there are i < j with
sigma(i) > sigma(j). Exchanging the two values changes the sum by
(tau_sigma(i) - tau_sigma(j)) (v_j - v_i) >= 0 and lowers the number of
inversions. Induct. QED

## 1. Reductions

Throughout this section M = [[alpha,beta],[gamma,delta]] >= 0, n >= 1,
D_1, ..., D_n are positive diagonal matrices, and for a sequence
g = (g(1), ..., g(n)) of indices in 1..n

    Pi_M(g) = D_g(1) M D_g(2) M ... D_g(n) M,
    Z_M(g) = tr Pi_M(g),      R_M(g) = rho(Pi_M(g)).

**Lemma 1.1 (only alpha, delta and beta gamma matter).** Z_M(g) is a
polynomial in alpha, delta, beta gamma and the entries of the D_i. Also
det Pi_M(g) = (alpha delta - beta gamma)^n prod_k det D_g(k). Hence
Z_M(g), det Pi_M(g) and R_M(g) are unchanged when M is replaced by the
symmetric matrix

    M^s = [[alpha, b0],[b0, delta]],      b0 = sqrt(beta gamma),

which has the same determinant as M.

*Proof.* For matrices A_1, ..., A_n,
tr(A_1 ... A_n) = sum over sigma in {1,2}^n of
prod_{k=1..n} A_k(sigma_k, sigma_{k+1}), with sigma_{n+1} = sigma_1. Here
A_k(x,y) = D_g(k)(x) M(x,y). Going once around the cyclic sequence sigma,
the number of k with (sigma_k, sigma_{k+1}) = (1,2) equals the number
with (2,1), say j. So prod_k M(sigma_k, sigma_{k+1}) =
alpha^i delta^m (beta gamma)^j for some i, m >= 0. This proves the first
claim. The determinant formula is multiplicativity. By Fact 0.1,
R_M(g) = (Z + sqrt(Z^2 - 4 Delta))/2 with Z = Z_M(g) and
Delta = det Pi_M(g), so it is unchanged too. QED

**Lemma 1.2 (cycles, and R against Z).**
(a) For every n >= 1 and every sequence g, repeated indices allowed,
Z_M(g) and R_M(g) do not change when g is rotated cyclically or
reversed. So if g is a cyclic arrangement of 1..n and n >= 3, they depend
only on the Hamiltonian cycle on {1..n} whose edges are the pairs
{g(k), g(k+1)}.
(b) If g and g' are arrangements of the same multiset of indices, then
det Pi_M(g) = det Pi_M(g'), and R_M(g) <= R_M(g') if and only if
Z_M(g) <= Z_M(g').

*Proof.* (a) Rotation: tr(XY) = tr(YX) and det(XY) = det(YX), and R is a
function of trace and determinant (Fact 0.1). Reversal: by Lemma 1.1 we
may take M symmetric. Then Pi(g)^T = M D_g(n) M ... M D_g(1), whose trace
equals tr(D_g(n) M ... D_g(1) M) = Z(g reversed), and the determinant is
the same. For n >= 3 two cyclic arrangements of 1..n with the same set of edges
differ by a rotation and possibly a reversal: from any vertex the edges
determine the cyclic order up to its direction.
(b) The determinant is (det M)^n prod_k det D_g(k) =: Delta in both
cases. By Fact 0.1, R = (Z + sqrt(Z^2 - 4 Delta))/2, where Z >= 0 and
Z^2 >= 4 Delta. On the set of such Z the map
Z -> Z + sqrt(Z^2 - 4 Delta) is strictly increasing, being the sum of a
strictly increasing and a nondecreasing function. QED

## 2. The variational formula

In Sections 2 and 3, M = [[alpha,beta],[beta,delta]] is symmetric and
nonnegative with beta > 0 and (alpha, delta) != (0,0). So M is of its own
type in the sense of Definition 0.3. Let supp M be the set of pairs (x,y)
of states with M(x,y) > 0.

**Definitions.** For p in [0,1] let b(p) be the law on {1,2} with
b(p)(2) = p, and eta(p) = -p ln p - (1-p) ln(1-p), with 0 ln 0 = 0. Let
Pcal be the set of probability vectors pi on {1,2}^2 with pi(x,y) = 0
whenever M(x,y) = 0. For pi in Pcal its first marginal is
x -> sum_y pi(x,y) and its second marginal is y -> sum_x pi(x,y). Put

    Phi(pi) = - sum pi(x,y) ln pi(x,y) + sum_{(x,y) in supp M} pi(x,y) ln M(x,y),

    E(p,q) = sup { Phi(pi) : pi in Pcal, first marginal b(p),
                   second marginal b(q) } - (eta(p) + eta(q))/2,

with E(p,q) = -infinity if there is no such pi. Since M is symmetric,
transposing pi shows E(p,q) = E(q,p). Put eps(p) = E(p,p). For a positive
diagonal matrix D put U_D(p) = (1-p) ln D(1) + p ln D(2), so that
U_D(p) = ln D(1) + p tau(D).

**Proposition 2.1.** Let n >= 1, let Delta_1, ..., Delta_n be positive
diagonal matrices, A_k = Delta_k M and X = A_1 A_2 ... A_n. Write
U_k = U_{Delta_k}. Then:

(a) for every p in [0,1]^n,
    sum_{k=1..n} [ E(p_k, p_{k+1}) + U_k(p_k) ] <= ln rho(X);

(b) there is p* in (0,1)^n with equality in (a), and such that for every
k there is pi_k in Pcal with marginals b(p*_k) and b(p*_{k+1}) and with
pi_k(x,y) > 0 for all (x,y) in supp M.

*Proof.* Each A_k is of the type of M. For n = 1, X = A_1 has positive
off-diagonal entries. For n >= 2, X is positive by Fact 0.4. So Fact 0.2
applies to X: R := rho(X) > 0 and there is a positive vector u_1 with
X u_1 = R u_1. Define u_n = A_n u_1 and then u_k = A_k u_{k+1} for
k = n-1, ..., 2 (nothing to define if n = 1). Each u_k is positive,
because A_k has no zero row. Put lambda_1 = R and lambda_k = 1 for
k >= 2. Then

    A_k u_{k+1} = lambda_k u_k   for all k modulo n,   prod_k lambda_k = R.

(For k = 1: A_1 u_2 = A_1 A_2 ... A_n u_1 = R u_1.) Define

    Q_k(x,y) = A_k(x,y) u_{k+1}(y) / (lambda_k u_k(x)).

Q_k is nonnegative with row sums 1, and Q_k(x,y) > 0 exactly on supp M.

(a) Let p in [0,1]^n. If some E(p_k,p_{k+1}) is -infinity there is
nothing to prove. Otherwise choose, for each k, any pi_k in Pcal with
marginals mu_k := b(p_k) and mu_{k+1} = b(p_{k+1}). Let
omega_k(x,y) = mu_k(x) Q_k(x,y), a probability vector on pairs. If
pi_k(x,y) > 0 then M(x,y) > 0 and mu_k(x) >= pi_k(x,y) > 0, so
omega_k(x,y) > 0. Fact 0.5 gives sum pi_k ln(pi_k/omega_k) >= 0. Here

    ln omega_k(x,y) = ln mu_k(x) + ln Delta_k(x) + ln M(x,y)
                      + ln u_{k+1}(y) - ln lambda_k - ln u_k(x).

Write H(pi) = - sum pi ln pi and <mu, ln u> = sum_x mu(x) ln u(x). Since
the first marginal of pi_k is mu_k and the second is mu_{k+1},
sum pi_k(x,y) ln mu_k(x) = -eta(p_k), sum pi_k(x,y) ln Delta_k(x) =
U_k(p_k), sum pi_k(x,y) ln u_k(x) = <mu_k, ln u_k> and
sum pi_k(x,y) ln u_{k+1}(y) = <mu_{k+1}, ln u_{k+1}>. So

    0 <= - H(pi_k) + eta(p_k) - U_k(p_k) - sum pi_k(x,y) ln M(x,y)
         - <mu_{k+1}, ln u_{k+1}> + ln lambda_k + <mu_k, ln u_k>,

that is,

    Phi(pi_k) - eta(p_k) + U_k(p_k)
        <= ln lambda_k + <mu_k, ln u_k> - <mu_{k+1}, ln u_{k+1}>.      (2.1)

Sum over k modulo n. The right side telescopes to ln R, and
sum_k eta(p_k) = sum_k (eta(p_k) + eta(p_{k+1}))/2. So

    sum_k [ Phi(pi_k) - (eta(p_k)+eta(p_{k+1}))/2 + U_k(p_k) ] <= ln R.

The pi_k were arbitrary and independent of one another, so we may take
the supremum over each, which gives (a).

(b) The matrix Qbar = Q_1 Q_2 ... Q_n has entries
Qbar(x,y) = X(x,y) u_1(y) / (R u_1(x)). It is stochastic with positive
off-diagonal entries, say Qbar = [[1-x0, x0],[y0, 1-y0]] with x0, y0 > 0.
The row vector mu_1 = (y0, x0)/(x0+y0) is positive and mu_1 Qbar = mu_1.
Define mu_{k+1} = mu_k Q_k for k = 1, ..., n-1. Then
mu_n Q_n = mu_1 Qbar = mu_1, so mu_{k+1} = mu_k Q_k for all k modulo n.
Each mu_k is a positive probability vector, because Q_k has positive
off-diagonal entries. Put p*_k = mu_k(2) in (0,1) and
pi_k(x,y) = mu_k(x) Q_k(x,y). Then pi_k is in Pcal, is positive exactly
on supp M, and has marginals mu_k and mu_k Q_k = mu_{k+1}. For this
choice omega_k = pi_k, so (2.1) holds with equality for every k, and the
sum is ln R. Hence sum_k [E(p*_k,p*_{k+1}) + U_k(p*_k)] >= ln R, and
equality follows from (a). QED

## 3. The sign lemma

M is as in Section 2. Let Omega be the set of (p,q) in (0,1)^2 for which
some pi in Pcal with marginals b(p), b(q) is positive on all of supp M.
A law pi on pairs with marginals b(p), b(q) is determined by z = pi(2,2):

    pi(2,2) = z,  pi(2,1) = p - z,  pi(1,2) = q - z,  pi(1,1) = 1 - p - q + z.

Write A = z, B = p - z, C = q - z, G = 1 - p - q + z for these four masses.
The matching entries of M are delta, beta, beta, alpha.

**Lemma 3.1 (shape of Omega).**
(1) If alpha > 0 and delta > 0, then Omega = (0,1)^2.
(2) If delta = 0, then Omega = {p > 0, q > 0, p + q < 1}.
(3) If alpha = 0, then Omega = {p < 1, q < 1, p + q > 1}.
In each case: if (p,q) and (p',q') are in Omega with p <= p' and
q <= q', then the rectangle [p,p'] x [q,q'] is contained in Omega.

*Proof.* (1) A, B, C, G > 0 means max(0, p+q-1) < z < min(p,q), and such z
exists exactly when 0 < p < 1 and 0 < q < 1. (2) A = 0 is forced, and
B, C, G > 0 means p > 0, q > 0, p + q < 1. (3) G = 0 is forced, so
z = p + q - 1, and A, B, C > 0 means p + q > 1, q < 1, p < 1. For the
last claim take (x,y) in the rectangle: 0 < p <= x <= p' < 1, the same
for y, and x + y <= p' + q' < 1 in case (2), x + y >= p + q > 1 in case
(3). QED

**Lemma 3.2 (sign lemma).** E is finite and twice continuously
differentiable on Omega, and at every point of Omega the mixed derivative
E_pq is < 0 if det M < 0 and > 0 if det M > 0. In cases (2) and (3) of
Lemma 3.1, det M = -beta^2 < 0 and

    E_pq = -1/(1 - p - q)   in case (2),     E_pq = -1/(p + q - 1)   in case (3).

In case (1), with A, B, C, G evaluated at the maximizing z,

    E_pq = det M / ( beta^2 A G (1/A + 1/B + 1/C + 1/G) ).            (3.1)

*Proof.* The term (eta(p)+eta(q))/2 is smooth on (0,1)^2 and has zero
mixed derivative, so it suffices to treat V(p,q) := E(p,q) +
(eta(p)+eta(q))/2, the supremum of Phi.

Case (2). For (p,q) in Omega the only admissible pi has z = 0, so
V = -p ln p - q ln q - (1-p-q) ln(1-p-q) + (1-p-q) ln alpha
+ (p+q) ln beta. This is smooth on Omega, V_p = -ln p + ln(1-p-q)
- ln alpha + ln beta and V_pq = -1/(1-p-q).

Case (3). The only admissible pi has z = p + q - 1, so
V = -(p+q-1) ln(p+q-1) - (1-q) ln(1-q) - (1-p) ln(1-p)
+ (p+q-1) ln delta + (2-p-q) ln beta, V_p = -ln(p+q-1) + ln(1-p)
+ ln delta - ln beta and V_pq = -1/(p+q-1).

Case (1). Fix (p,q) in (0,1)^2 and put z- = max(0, p+q-1),
z+ = min(p,q), so z- < z+. The admissible laws are the pi with
z in [z-, z+], and Phi of that law is

    F(z,p,q) = - A ln A - B ln B - C ln C - G ln G
               + A ln delta + (B + C) ln beta + G ln alpha.

F is continuous in z on [z-, z+]. On the open interval,

    F_z  = ln( B C alpha delta / (A G beta^2) ),
    F_zz = - (1/A + 1/B + 1/C + 1/G) < 0.

As z decreases to z-, A G tends to 0 while B C stays bounded away from 0
(if z- = 0 then B -> p, C -> q; if z- = p+q-1 > 0 then B -> 1-q,
C -> 1-p), so F_z -> +infinity. As z increases to z+, B C tends to 0
while A -> z+ > 0 and G -> 1 - max(p,q) > 0, so F_z -> -infinity. Hence
F_z has exactly one zero z*(p,q) in (z-, z+), and by concavity it is the
unique maximizer of F(., p, q) on [z-, z+]. So V(p,q) = F(z*(p,q), p, q).
The set W = {(z,p,q): 0 < p,q < 1, z- < z < z+} is open and F is
infinitely differentiable on W. Since F_zz != 0, the implicit function
theorem gives near each (p0,q0) an infinitely differentiable function
z(p,q) with z(p0,q0) = z*(p0,q0), with (z(p,q),p,q) in W and
F_z(z(p,q),p,q) = 0. Because F_z(., p, q) has only one zero in (z-, z+),
z(p,q) = z*(p,q). So z* is infinitely differentiable on (0,1)^2, hence so
is V. Differentiating, V_p = F_z z*_p + F_p = F_p at z = z*, then
V_pq = F_pq + F_pz z*_q, and differentiating F_z(z*(p,q),p,q) = 0 in q
gives z*_q = -F_zq/F_zz. So

    V_pq = F_pq - F_pz F_qz / F_zz.

Now F_p = ln(G/B) + ln(beta/alpha) and F_q = ln(G/C) + ln(beta/alpha),
so F_pq = -1/G, F_pz = 1/G + 1/B and F_qz = 1/G + 1/C. With
Sigma = 1/A + 1/B + 1/C + 1/G,

    V_pq = [ -(1/G) Sigma + (1/G + 1/B)(1/G + 1/C) ] / Sigma
         = [ 1/(BC) - 1/(AG) ] / Sigma.

At z = z* we have F_z = 0, that is 1/(BC) = alpha delta/(beta^2 A G).
So 1/(BC) - 1/(AG) = (alpha delta - beta^2)/(beta^2 A G), which is (3.1).
Its sign is the sign of det M. QED

**Corollary 3.3.** Let (p,q) and (p',q') be in Omega with p <= p' and
q <= q'. Then

    E(p,q') + E(p',q) - E(p,q) - E(p',q') = - int_p^p' int_q^q' E_xy dy dx,

which is >= 0 if det M < 0 and <= 0 if det M > 0, and is nonzero if
det M != 0, p < p' and q < q'. (If p = p' or q = q' both sides are 0.) In particular, if (p,p) and (q,q) are in
Omega and p != q, then

    2 E(p,q) > eps(p) + eps(q)  if det M < 0,
    2 E(p,q) < eps(p) + eps(q)  if det M > 0.

*Proof.* The rectangle lies in Omega (Lemma 3.1), where E is twice
continuously differentiable, so the identity is the fundamental theorem
of calculus applied twice. The integrand is continuous and, when det M != 0, has a strict
sign (Lemma 3.2). For the last claim take the rectangle with corners
(min(p,q), min(p,q)) and (max(p,q), max(p,q)) and use
E(p,q) = E(q,p). QED

## 4. Two cycle lemmas

Let n >= 3 and let c(i,j) = c(j,i) be real numbers, defined for
i != j in {1..n}. Call c *sub* if

    c(i,j') + c(i',j) >= c(i,j) + c(i',j')                             (4.1)

whenever i <= i', j <= j' and the four pairs involved consist of distinct
indices (i != j, i' != j', i != j', i' != j). Call c *super* if the
reverse inequality

    c(i,j) + c(i',j') >= c(i,j') + c(i',j)                             (4.2)

holds under the same conditions. For a Hamiltonian cycle Gamma on
{1..n} let c(Gamma) be the sum of c over its n edges.

A Hamiltonian cycle is written as a cyclic sequence. If
(..., x, y_1, y_2, ..., y_t, d, ...) is such a sequence with x != d, then
*reversing the segment* y_1..y_t gives the Hamiltonian cycle
(..., x, y_t, ..., y_1, d, ...). It has the same edges except that
{x, y_1} and {y_t, d} are replaced by {x, y_t} and {y_1, d}. In
particular every edge with no end in the segment, and every edge inside
the segment, is kept.

**Lemma 4.1 (the cycle C-).** Let F- be the set of pairs i < j with
i + j = n, or i + j = n + 2, or {i,j} = {1,n}, or (n even)
{i,j} = {n/2, n/2 + 1}. Then F- is the edge set of a Hamiltonian cycle
C-. If c is sub, then c(Gamma) <= c(C-) for every Hamiltonian cycle
Gamma.

*Proof.* Let K = floor(n/2). For 1 <= k <= K let P_k be the path with
vertex set V_k = {1..k} union {n+1-k..n} (2k distinct vertices, since
2k <= n) and edges

    {1,n};   {i, n-i} for 1 <= i <= k-1;   {n+1-i, i+1} for 1 <= i <= k-1.

Induction on k shows that P_k is a path with ends k and n+1-k: P_1 is
the edge {1,n}, and P_{k+1} is P_k with the new vertex n-k attached to
the end k and the new vertex k+1 attached to the end n+1-k.

*Step 1: the only Hamiltonian cycle containing P_K is C-.* If n = 2K,
P_K contains all vertices and has ends K and K+1, so the cycle is P_K
plus the edge {n/2, n/2+1}. Its edges are {1,n}, the pairs with sum n
({i, n-i}, 1 <= i <= n/2 - 1), the pairs with sum n+2 ({i+1, n+1-i},
1 <= i <= n/2 - 1), and {n/2, n/2+1}. This is F-. If n = 2K+1, P_K
misses only the vertex K+1 and has ends K and K+2, so the cycle is P_K
plus {K, K+1} (sum n) and {K+1, K+2} (sum n+2). Its edges are {1,n}, the
pairs {i, n-i} for 1 <= i <= K and the pairs {i+1, n+1-i} for
1 <= i <= K, which is F-. In both cases F- is therefore the edge set of
a Hamiltonian cycle.

*Step 2: for every Hamiltonian cycle Gamma and every k <= K there is a
Hamiltonian cycle Gamma_k containing P_k with c(Gamma_k) >= c(Gamma).*

k = 1. If {1,n} is an edge of Gamma take Gamma_1 = Gamma. Otherwise write
Gamma = (1, b, ..., n, d, ...), where b != n and d != 1 because n is not
a neighbour of 1. Reverse the segment b..n (legitimate since d != 1).
The sum changes by c(1,n) + c(b,d) - c(1,b) - c(n,d). This is >= 0 by
(4.1) with (i,i',j,j') = (1,d,b,n): 1 <= d and b <= n.

From k to k+1, where k+1 <= K, that is 2k + 2 <= n. The set
O = {k+1, ..., n-k} of vertices outside P_k has n - 2k >= 2 elements and
contains the two different vertices k+1 and n-k.

First exchange. Write Gamma_k = (P_k read from n+1-k to k, b_1, ..., b_m)
with m = n - 2k and {b_1..b_m} = O. If b_1 = n-k do nothing. Otherwise
n-k = b_t with 2 <= t <= m; let d = b_{t+1} if t < m and d = n+1-k if
t = m. Reverse the segment b_1..b_t. The sum changes by
c(k,n-k) + c(b_1,d) - c(k,b_1) - c(n-k,d), which is >= 0 by (4.1) with
(i,i',j,j') = (k, d, b_1, n-k): k <= d because d is in O or d = n+1-k, and
b_1 <= n-k because b_1 is in O. The reversal is legitimate: d != k (d is
in O or is n+1-k, and neither is k), and the segment b_1..b_t consists of
vertices of O, so no edge of P_k is touched. The new cycle Gamma'
contains the path P' = (n+1-k, ..., k, n-k), that is P_k with n-k
attached to the end k.

Second exchange. Write Gamma' = (P' read from n-k to n+1-k,
e_1, ..., e_{m-1}), where {e_1..e_{m-1}} = O minus {n-k}, which contains
k+1. If e_1 = k+1 do nothing. Otherwise k+1 = e_t with 2 <= t <= m-1;
let d = e_{t+1} if t < m-1 and d = n-k if t = m-1. Reverse the segment
e_1..e_t. The sum changes by
c(n+1-k,k+1) + c(e_1,d) - c(n+1-k,e_1) - c(k+1,d), which is >= 0 by
(4.1) with (i,i',j,j') = (k+1, e_1, d, n+1-k): k+1 <= e_1 because e_1 is
in O, and d <= n+1-k because d is in O. The reversal is legitimate:
d != n+1-k because n+1-k is not in O, and the segment e_1..e_t consists
of vertices outside P', so no edge of P' is touched. The new cycle
contains P' and the edge {n+1-k, k+1}, that is, it contains P_{k+1}. Call
it Gamma_{k+1}.

In each use of (4.1) the four pairs consist of distinct indices, because
each of them is an edge of the cycle before the reversal or of the cycle
after it, and both are Hamiltonian cycles on n >= 3 vertices. The case
i = i' or j = j' is allowed in (4.1), so nothing else is needed.

*Conclusion.* Gamma_K contains P_K, so Gamma_K = C- by Step 1, and
c(C-) >= c(Gamma). QED

**Lemma 4.2 (the cycle C+).** Let F+ be the set of pairs i < j with
j - i = 2, or {i,j} = {1,2}, or {i,j} = {n-1,n}. Then F+ is the edge set
of a Hamiltonian cycle C+, namely (1, 3, 5, ..., 6, 4, 2). If c is super,
then c(Gamma) <= c(C+) for every Hamiltonian cycle Gamma.

*Proof.* For 2 <= k <= n let P_k be the path on {1..k} with edges {1,2}
and {i-1, i+1} for 2 <= i <= k-1. By induction it is a path with ends
k-1 and k: P_2 is the edge {1,2}, and P_{k+1} is P_k with the new vertex
k+1 attached to the end k-1. P_n contains all vertices and has ends n-1
and n, so the only Hamiltonian cycle containing P_n is P_n plus
{n-1,n}, with edge set F+.

Let Gamma be a Hamiltonian cycle. We build Hamiltonian cycles Gamma_k
containing P_k with c(Gamma_k) >= c(Gamma), for k = 2, ..., n.

k = 2. If {1,2} is an edge take Gamma_2 = Gamma. Otherwise
Gamma = (1, b, ..., 2, d, ...) with b != 2 and d != 1, because 2 is not a
neighbour of 1. Reverse the segment b..2 (legitimate since d != 1). The
sum changes by c(1,2) + c(b,d) - c(1,b) - c(2,d) >= 0, by (4.2)
with (i,i',j,j') = (1, d, 2, b): 1 <= d and 2 <= b.

From k to k+1 <= n. Write Gamma_k = (P_k read from k to k-1,
b_1, ..., b_m) with m = n - k >= 1 and {b_1..b_m} = {k+1..n}. If
b_1 = k+1 do nothing. Otherwise k+1 = b_t with 2 <= t <= m; let
d = b_{t+1} if t < m and d = k if t = m. Reverse the segment b_1..b_t.
The sum changes by c(k-1,k+1) + c(b_1,d) - c(k-1,b_1) - c(k+1,d) >= 0, by
(4.2) with (i,i',j,j') = (k-1, d, k+1, b_1): k-1 <= d because d >= k, and
k+1 <= b_1 because b_1 is in {k+1..n}. The reversal is legitimate:
d != k-1 because d >= k, and the segment b_1..b_t consists of vertices
outside P_k, so no edge of P_k is touched. The new cycle contains P_k and
the edge {k-1, k+1}, that is P_{k+1}.

In each use of (4.2) the four pairs consist of distinct indices, for the
reason given in the proof of Lemma 4.1.

Finally Gamma_n contains P_n, so Gamma_n = C+ and c(C+) >= c(Gamma). QED

## 5. Proof of Part A

Let M = [[alpha,beta],[gamma,delta]] >= 0, n >= 3 and D_i = diag(s_i,t_i)
as in the statement, so tau(D_1) <= ... <= tau(D_n). By Lemma 1.2(a),
R(g) and Z(g) depend only on the Hamiltonian cycle of g, so "maximal at
the cycle C-" has a meaning. By Lemma 1.2(b) the statements for R and
for Z are equivalent, and by Lemma 1.1 we may and do replace M by the
symmetric matrix M^s, which has the same determinant. From here to the
end of the proof of (i), (ii) and (iii) the letter beta stands for the
off-diagonal entry sqrt(beta gamma) of M^s. So
M = [[alpha,beta],[beta,delta]] with beta >= 0.

**(iii).** If det M = 0 then alpha delta = beta^2, so M = v v^T with
v = (sqrt(alpha), sqrt(delta))^T. Then
Pi(g) = D_g(1) v (prod_{k=2..n} v^T D_g(k) v) v^T, so
Z(g) = prod_{k=1..n} v^T D_k v, which does not depend on g. Since
det Pi(g) = 0, R(g) = Z(g) by Fact 0.1.

**Reduction of (i) and (ii) to positive M.** Z(g) is a polynomial in
(alpha, beta, delta). If det M < 0, then beta > 0 and
M_e = [[alpha+e, beta],[beta, delta+e]] is positive with det M_e < 0 for
all small e > 0. If det M > 0, then alpha, delta > 0 and
M_e = [[alpha, beta+e],[beta+e, delta]] is positive with det M_e > 0 for
all small e > 0. If Z_{M_e}(g) <= Z_{M_e}(g*) for all small e > 0, then
Z_M(g) <= Z_M(g*) by letting e -> 0. So assume M positive, symmetric,
with det M != 0. Then Sections 2 and 3 apply with Omega = (0,1)^2.

**(i) and (ii).** Let g be any cyclic arrangement. Apply Proposition
2.1 with Delta_k = D_g(k): there is p* in (0,1)^n with

    ln R(g) = sum_k [ E(p*_k, p*_{k+1}) + U_{D_g(k)}(p*_k) ].

Choose a bijection r from positions {1..n} to ranks {1..n} such that
r(k) < r(k') implies p*_k <= p*_k', and put v_{r(k)} = p*_k, so
v_1 <= ... <= v_n, all in (0,1). Put c(i,j) = E(v_i, v_j) for i != j. It
is symmetric. By Corollary 3.3 (with p = v_i <= p' = v_i' and
q = v_j <= q' = v_j' for i <= i', j <= j'), c is sub if det M < 0 and
super if det M > 0. Let Gamma be the Hamiltonian cycle with edges
{r(k), r(k+1)}. Then
sum_k E(p*_k, p*_{k+1}) = c(Gamma) <= c(C*), where C* = C- if det M < 0
(Lemma 4.1) and C* = C+ if det M > 0 (Lemma 4.2).

For the remaining terms, U_{D_i}(p) = ln s_i + p tau(D_i), so
sum_k U_{D_g(k)}(p*_k) = sum_i ln s_i + sum_k tau(D_g(k)) v_{r(k)}
<= sum_i ln s_i + sum_i tau(D_i) v_i by Fact 0.6, because tau(D_i) and
v_i are both nondecreasing in i.

Now let g* be a cyclic arrangement whose Hamiltonian cycle is C*, and
use the test point p'_k = v_{g*(k)} in Proposition 2.1(a) for the
matrices Delta_k = D_g*(k):

    ln R(g*) >= sum_k [ E(v_g*(k), v_g*(k+1)) + U_{D_g*(k)}(v_g*(k)) ]
              = c(C*) + sum_i ln s_i + sum_i tau(D_i) v_i
             >= c(Gamma) + sum_k U_{D_g(k)}(p*_k) = ln R(g).

So R is maximal at C*, and so is Z by Lemma 1.2(b). Since g was arbitrary, this proves (i) and
(ii) for every numbering with t_1/s_1 <= ... <= t_n/s_n, whatever the
order chosen among equal ratios.

**The four-letter identity.** Let D_a = diag(s_a,t_a) and
D_b = diag(s_b,t_b). Both sides of the identity depend on M only through
alpha, delta and beta gamma (Lemma 1.1 for the left side), so take M
symmetric with off-diagonal entry b0 = sqrt(beta gamma). Let
X = D_a M D_b, so X^T = D_b M D_a. Then
Z(a,b,a,b) = tr(X M X M), and, rotating the cyclic word a,a,b,b to
a,b,b,a, Z(a,a,b,b) = tr(D_a M D_b M D_b M D_a M) = tr(X M X^T M). With
J = [[0,1],[-1,0]] we have X - X^T = (X12 - X21) J and, for symmetric M,
M J M = det(M) J. Hence

    Z(a,b,a,b) - Z(a,a,b,b) = (X12 - X21) tr(X M J M)
                            = (X12 - X21) det(M) tr(X J)
                            = - det(M) (X12 - X21)^2,

since tr(XJ) = X21 - X12. Finally X12 = s_a b0 t_b and X21 = t_a b0 s_b,
so (X12 - X21)^2 = beta gamma (s_a t_b - s_b t_a)^2.

For n = 4 with D_1 = D_2 = D_a and D_3 = D_4 = D_b, where
t_a/s_a < t_b/s_b, the cycle C- is (1,3,2,4), the word a,b,a,b, and C+ is
(1,3,4,2), the word a,b,b,a, a rotation of a,a,b,b. If beta gamma > 0
(in the original meaning of beta and gamma) the identity
gives Z(C-) < Z(C+) when det M > 0 and Z(C+) < Z(C-) when det M < 0. So
neither cycle is maximal on the other side of det M = 0. This completes
Part A. QED

## 6. Proof of Part B

**Setting and definitions.** For a positive integer N' let nu(N') be the
exponent of 2 in N' and odd(N') = N'/2^nu(N').

*B1.* M = [[a,b],[e,d]] with integers a,d >= 0, b,e >= 1,
(a,d) != (0,0) and det M odd. For integers c, f >= 0 the map sends a pair
(x,y) of positive odd integers to (odd(ax+by+c), odd(ex+dy+f)). A *closed
lap of length L >= 1 with halving word* ((w_i,v_i))_{i in Z/L} *for the
offsets (c,f)* is a family of positive odd integers x_i, y_i (i in Z/L)
with

    2^{w_i} x_{i+1} = a x_i + b y_i + c,   2^{v_i} y_{i+1} = e x_i + d y_i + f.   (6.1)

Since x_{i+1} and y_{i+1} are odd, (6.1) says exactly that the map sends
(x_i,y_i) to (x_{i+1},y_{i+1}) and that w_i, v_i are the numbers of
halvings. The letters are pairs (w,v) of positive integers,
D_(w,v) = diag(2^-w, 2^-v), and c0, f0 >= 0 are fixed integers, not both
0, with c0 = a+b and f0 = e+d modulo 2. S = sum_i (w_i + v_i). The map is
defined on all pairs of positive odd integers (ax+by+c >= b >= 1 and
ex+dy+f >= e >= 1). For the offsets (c,f) = (N c0, N f0) with N odd, and
x, y odd, ax+by+c = a+b+c0 = 0 and ex+dy+f = e+d+f0 = 0 modulo 2, so both
numbers of halvings are at least 1: the halving word of every closed lap
of the map is a word of letters.

*B2.* M = [[a,b],[1,0]] with integers a,b >= 1, a+b odd. A closed lap of
length L with halving word (w_i) for the offset c is a family of positive
odd integers x_i (i in Z/L) with

    2^{w_i} x_{i+1} = a x_i + b x_{i-1} + c.                           (6.2)

Letters are positive integers w, D_w = diag(2^-w, 1), c0 = 1 and
S = sum_i w_i. For positive odd c and positive odd x_i, x_{i-1} the number
a x_i + b x_{i-1} + c is positive and is a + b + c = 0 modulo 2, so every
number of halvings is at least 1: the halving word of every closed lap,
for every positive odd offset c = N c0, is a word of letters.

In both families a word l = (l_1, ..., l_L) is *realizable* if for some
positive odd N it is the halving word of a closed lap for the offsets
N c0 (and N f0). Put N_i = D_{l_i} M, P = N_L N_{L-1} ... N_1 and
Q = 2^S P.

*An ordering along C- or C+.* A closed lap may be started at any of its
states, so a word is realizable if and only if its rotations are. Which
starting point is used to write a cyclic word is therefore irrelevant.
That its direction is irrelevant as well follows from the first claim of
Theorem B below and Lemma 1.2(a).

In both families M is nonnegative with positive off-diagonal entries and
(M_11, M_22) != (0,0), so every N_i is of the type of M (Definition 0.3).

**Lemma 6.1 (state form).** Let kappa = (c,f)^T in B1 and
kappa = (c,0)^T in B2, with c, f real. Let z_i = (x_i,y_i)^T in B1 and
z_i = (x_i, x_{i-1})^T in B2. Real numbers x_i (and y_i) satisfy (6.1),
respectively (6.2), for all i in Z/L if and only if

    z_{i+1} = D_{l_i} (M z_i + kappa)   for all i in Z/L.              (6.3)

In that case z_1 = P z_1 + v(kappa), where

    v(kappa) = sum_{i=1..L} N_L N_{L-1} ... N_{i+1} D_{l_i} kappa

(the term i = L is D_{l_L} kappa). If kappa >= 0 and kappa != 0, then
v(kappa) >= 0 and v(kappa) != 0. Conversely, if vectors z_i (i in Z/L)
satisfy (6.3), then they arise in this way from a solution of (6.1),
respectively (6.2).

*Proof.* In B1, (6.3) is (6.1) divided by the powers of 2. In B2 the
first coordinate of (6.3) is (6.2) divided by 2^{w_i}, and the second is
the identity x_i = x_i. Iterating (6.3) from i = 1 to L gives
z_1 = z_{L+1} = P z_1 + v(kappa). All terms of v(kappa) are >= 0 and the
term D_{l_L} kappa is nonzero. For the converse in B1 take (x_i,y_i) =
z_i. In B2 let x_i be the first coordinate of z_i; the second coordinate
of (6.3) says that the second coordinate of z_{i+1} is x_i, for all i in
Z/L, so z_i = (x_i, x_{i-1})^T, and the first coordinate of (6.3) is
(6.2). QED

**Lemma 6.2 (parity).** The lap system (6.1), respectively (6.2), is a
square system of linear equations with integer coefficients in the
unknowns (x_i, y_i), respectively (x_i), and its determinant is odd.
Consequently, for every real right-hand side it has exactly one real
solution, and for the offsets (c0,f0), respectively c0 = 1, every
coordinate of the solution is, in lowest terms, a fraction m'/n' with m'
and n' odd.

*Proof.* Let Acal be the coefficient matrix. In B1, reduce modulo 2: the
terms 2^{w_i} x_{i+1} and 2^{v_i} y_{i+1} vanish because w_i, v_i >= 1, so
Acal is congruent to the block diagonal matrix with L blocks -M, and
det Acal = (det M)^L = 1 modulo 2. In B2, Acal is congruent to
a I + b Sh, where Sh is the permutation matrix of i -> i-1 on Z/L;
exactly one of a, b is odd, so Acal is congruent to I or to Sh, and
det Acal is odd. So Acal is invertible, and by the adjugate formula the
entries of Acal^{-1} lie in the ring Z_(2) of fractions with odd
denominator. Hence the solution for integer offsets lies in Z_(2).
Reduction modulo 2 is a ring homomorphism from Z_(2) to the field with 2
elements. In B1 the reduced equations read M (x_i,y_i)^T = (c0,f0)^T =
(a+b, e+d)^T = M (1,1)^T, and M is invertible modulo 2, so x_i = y_i = 1
modulo 2. In B2 they read a x_i + b x_{i-1} = 1, that is x_i = 1 for all
i (if a is odd) or x_{i-1} = 1 for all i (if b is odd). An element of
Z_(2) has odd denominator in lowest terms, and if it is 1 modulo 2 its
numerator is odd too. QED

**Lemma 6.3.** rho(P) != 1.

*Proof.* P is nonnegative, so rho(P) is an eigenvalue (Fact 0.1). If
rho(P) = 1 there is z_1 != 0 with z_1 = P z_1. Defining z_{i+1} =
D_{l_i} M z_i for i = 1..L gives z_{L+1} = P z_1 = z_1, so (6.3) holds
with kappa = 0 for all i in Z/L. By the converse part of Lemma 6.1 the
homogeneous lap system has a solution that is not identically zero. This
contradicts Lemma 6.2. QED

**Theorem B, first claim: the word is realizable if and only if
rho(P) < 1.**

*Proof.* P has positive off-diagonal entries: for L = 1 it is of the
type of M, and for L >= 2 it is positive (Fact 0.4).

Suppose the word is realizable, by positive x_i (and y_i) for the
offsets N c0 (and N f0). By Lemma 6.1, z_1 = P z_1 + v with z_1 > 0,
v >= 0 and v != 0. Let l be the positive row vector of Fact 0.2 with
l P = rho(P) l. Then (1 - rho(P)) l z_1 = l v > 0 and l z_1 > 0, so
rho(P) < 1.

Conversely let rho(P) < 1, with eigenvalues lambda- <= lambda+ = rho(P).
Then det(I - P) = (1 - lambda+)(1 - lambda-) > 0, and

    (I - P)^{-1} = [[1 - P22, P12],[P21, 1 - P11]] / det(I - P)

is a positive matrix, because P11, P22 <= rho(P) < 1 (Fact 0.1) and
P12, P21 > 0. Let (x_i, y_i), respectively (x_i), be the solution of the
lap system for the offsets (c0,f0), respectively 1 (Lemma 6.2). By Lemma
6.1, z_1 = (I - P)^{-1} v(kappa0) with kappa0 >= 0, kappa0 != 0, so
z_1 > 0. Then z_{i+1} = D_{l_i}(M z_i + kappa0) > 0 for all i, because M
has no zero row. So all x_i (and y_i) are positive. By Lemma 6.2 each
of them, written in lowest terms m'/n', has m' and n' odd. Let N be the
least common multiple of the denominators n', a positive odd integer.
Then N m'/n' = m' (N/n') is a product of two odd integers, so N x_i (and
N y_i) are positive odd integers, and they satisfy the lap equations for
the offsets N c0 (and N f0). So the word is realizable.
QED

**Theorem B, second claim: rho(P) < 1 if and only if
tr Q < 2^S + (det M)^L and |det M|^L < 2^S.**

*Proof.* det D_(w,v) = 2^{-w-v} in B1 and det D_w = 2^{-w} in B2, so
det P = (det M)^L / 2^S and

    2^S det(I - P) = 2^S (1 - tr P + det P) = 2^S - tr Q + (det M)^L.

So the two inequalities say det(I - P) > 0 and |det P| < 1. (Q is an
integer matrix: 2^{w+v} D_(w,v) = diag(2^v, 2^w) and 2^w D_w =
diag(1, 2^w).) Let lambda- <= lambda+ = rho(P) be the eigenvalues of P,
which are real with |lambda-| <= lambda+ (Fact 0.1). If rho(P) < 1 then
det(I-P) = (1-lambda+)(1-lambda-) > 0 and |det P| = lambda+ |lambda-| < 1.
Conversely suppose det(I-P) > 0 and |det P| < 1. If lambda+ > 1 then
1 - lambda- < 0, so lambda- > 1 and det P > 1, a contradiction. And
lambda+ = 1 gives det(I-P) = 0. So rho(P) < 1. QED

**Theorem B, third claim (one ordering decides).** Let a multiset of
L >= 3 letters be given, numbered 1..L so that t/s is nondecreasing
(t/s = 2^{w-v} in B1 and 2^w in B2). An ordering of the multiset is a
word, and for a word l the matrix P is
D_{l_L} M ... D_{l_1} M = Pi_M(g) for the cyclic arrangement g that
reads the word backwards. By Part A (i), (ii) with n = L (det M != 0 in
both families: it is odd in B1 and equals -b in B2), rho(P) is largest,
over all orderings, at the ordering along C- if det M < 0 and along C+ if
det M > 0. By the first claim, every ordering is realizable if and only
if every ordering has rho(P) < 1, if and only if that one ordering has
rho(P) < 1, if and only if that one ordering is realizable. This
completes Part B. QED

## 7. Proof of Part C

**Setting.** Either family of Section 6, a finite set K of letters, and
N_k = D_k M for k in K. All words in this section are nonempty: a word has
length L >= 1, and an admissible length is an integer L >= 1 for which every
L mu_k is an integer. The empty word is left out because the quotient that
defines its rate would be 0/0, and because it is not the halving word of a
closed lap, whose length is at least 1 by definition.
For a word w = (l_1, ..., l_L) with letters in K and L >= 1,
P(w) = N_{l_L} ... N_{l_1}, rate(w) = (1/L) log_2 rho(P(w)),
r_k = log_2 rho(N_k), h(k,l) = (1/2) log_2 rho(N_k N_l). Since
rho(XY) = rho(YX), h(k,l) = h(l,k), and h(k,k) = r_k. Write
tau_k = tau(D_k) = ln(t_k/s_k); "the order by t/s" is the order by
tau_k. Let M^s be the symmetric matrix of Lemma 1.1. Its
off-diagonal entry is sqrt(b e) >= 1 in B1 and sqrt(b) >= 1 in B2, its
diagonal is that of M and is not (0,0), and det M^s = det M. Apply Lemma 1.1 and Lemma 1.2(a)
with n = L, with the matrices D_{l_1}, ..., D_{l_L} (the letters of the
word, listed with multiplicity) in the role of D_1, ..., D_n, and with
g = (L, L-1, ..., 1) and its reversal. For every word

    rho(P(w)) = rho(D_{l_1} M^s D_{l_2} M^s ... D_{l_L} M^s).           (7.1)

(Both lemmas hold for every L >= 1 and for repeated letters.)
So Sections 2 and 3 apply, with M^s in the role of M there; E, eps,
Omega and U_k = U_{D_k} are formed with M^s.

**7.1 One and two letters.** By Proposition 2.1 with n = 1 and n = 2 (and
E(p,q) = E(q,p)):

    (ln 2) r_k = max over p in [0,1] of [ eps(p) + U_k(p) ],            (7.2)
    2 (ln 2) h(k,l) = max over p,q in [0,1] of
                      [ 2 E(p,q) + U_k(p) + U_l(q) ].                   (7.3)

By Proposition 2.1(b) the maximum in (7.2) is attained at some p_k in
(0,1) with (p_k,p_k) in Omega, and the maximum in (7.3) at some (p,q)
in Omega. Fix such a p_k for every k in K.

**Lemma 7.1.** If tau_k != tau_l then p_k != p_l.

*Proof.* The set I of p in (0,1) with (p,p) in Omega is an open interval
(Lemma 3.1), eps is differentiable on I (Lemma 3.2), and p_k in I
maximizes eps + U_k over [0,1]. So eps'(p_k) + tau_k = 0. If p_k = p_l
then tau_k = tau_l. QED

**Lemma 7.2 (equal ratios).** If all letters of a word w of length L >= 1 have
the same t/s, then rate(w) = (1/L) sum_i r_{l_i}.

*Proof.* Then D_{l_i} = c_i D for a fixed D and scalars c_i > 0, so
P(w) = (prod c_i) (DM)^L and rho(N_{l_i}) = c_i rho(DM). QED

**7.2 The average of the one-letter rates.** Let w = (l_1..l_L) be a
word of length L >= 1 with letter frequencies mu, so that m(mu) = (1/L) sum_i r_{l_i}.

*Case det M < 0: m(mu) <= rate(w), strictly unless all letters of w have
the same t/s.* Put p_i = p_{l_i}. The points (p_i,p_i) are in Omega,
hence so are the points (p_i, p_{i+1}) (Lemma 3.1, rectangle with corners
on the diagonal). By (7.1), Proposition 2.1(a) and Corollary 3.3,

    ln rho(P(w)) >= sum_i [ E(p_i,p_{i+1}) + U_{l_i}(p_i) ]
                 >= sum_i [ (eps(p_i) + eps(p_{i+1}))/2 + U_{l_i}(p_i) ]
                  = sum_i [ eps(p_i) + U_{l_i}(p_i) ]
                  = (ln 2) sum_i r_{l_i}.

If not all letters have the same t/s, there is i with
tau_{l_i} != tau_{l_{i+1}} (cyclically), so p_i != p_{i+1} by Lemma 7.1
and the second inequality is strict by Corollary 3.3. If all letters
have the same t/s there is equality by Lemma 7.2.

*Case det M > 0: rate(w) <= m(mu), strictly unless all letters of w have
the same t/s.* This case occurs only in B1, and then a d > b e >= 1, so
M^s is positive and Omega = (0,1)^2. Let p* in (0,1)^L be the point of
Proposition 2.1(b) for the product in (7.1). By Corollary 3.3 and (7.2),

    ln rho(P(w)) = sum_i [ E(p*_i,p*_{i+1}) + U_{l_i}(p*_i) ]
                <= sum_i [ eps(p*_i) + U_{l_i}(p*_i) ]
                <= (ln 2) sum_i r_{l_i}.

Suppose both are equalities. The first forces p*_i = p*_{i+1} for all i
(Corollary 3.3), so all p*_i equal one number p in (0,1). The second
forces eps(p) + U_{l_i}(p) = (ln 2) r_{l_i} for every i, so p maximizes
eps + U_{l_i} over [0,1], and eps'(p) + tau_{l_i} = 0 for every i. Hence
all letters of w have the same t/s. Conversely, in that case there is
equality by Lemma 7.2.

**7.3 The upper end when det M < 0.**

**Lemma 7.3.** For every word w (and either sign of det M),
log_2 rho(P(w)) <= sum_i h(l_i, l_{i+1}).

*Proof.* With p* from Proposition 2.1(b) for the product in (7.1),
ln rho(P(w)) = (1/2) sum_i [ 2 E(p*_i,p*_{i+1}) + U_{l_i}(p*_i)
+ U_{l_{i+1}}(p*_{i+1}) ] <= (1/2) sum_i 2 (ln 2) h(l_i,l_{i+1}) by (7.3).
QED

**Lemma 7.4 (h is submodular when det M < 0).** Let det M < 0 and let
k, k', l, l' be letters with tau_k <= tau_k' and tau_l <= tau_l'. Then
h(k,l') + h(k',l) >= h(k,l) + h(k',l').

*Proof.* Let (p,q) in Omega attain (7.3) for (k,l) and (p',q') in Omega
attain it for (k',l'). Put p1 = min(p,p'), p2 = max(p,p'),
q1 = min(q,q'), q2 = max(q,q'). We use (p1,q2) as a test point for
(k,l') and (p2,q1) for (k',l).

The E terms: E(p1,q2) + E(p2,q1) >= E(p,q) + E(p',q'). Indeed, if
(p-p')(q-q') <= 0 the pair of points {(p1,q2),(p2,q1)} is the pair
{(p,q),(p',q')}. If (p-p')(q-q') > 0, the points (p,q) and (p',q') are
the corners (p1,q1) and (p2,q2) of a rectangle, and Corollary 3.3
applies.

The U terms: tau_k p1 + tau_k' p2 >= tau_k p + tau_k' p' (if p <= p'
both sides agree, and if p > p' the difference is
(tau_k' - tau_k)(p - p') >= 0), and in the same way
tau_l' q2 + tau_l q1 >= tau_l q + tau_l' q'. The constants ln D(1) are
the same on both sides. So
U_k(p1) + U_l'(q2) + U_k'(p2) + U_l(q1) >=
U_k(p) + U_l(q) + U_k'(p') + U_l'(q').

By (7.3), 2 (ln 2) [h(k,l') + h(k',l)] is at least the sum of the two
test values, which by the two displays is at least
2 (ln 2) [h(k,l) + h(k',l')]. QED

**Lemma 7.5 (opposite pairing).** Let a_1, ..., a_L be letters with
tau_{a_1} <= ... <= tau_{a_L}, let det M < 0, and let sigma be a
permutation of 1..L. Then
sum_i h(a_i, a_sigma(i)) <= sum_i h(a_i, a_{L+1-i}).

*Proof.* If sigma is not i -> L+1-i, let i be the least index with
sigma(i) != L+1-i. The values L+1-i' for i' < i are taken, so
sigma(i) < L+1-i, and L+1-i = sigma(i') for some i' > i. Exchange the
values at i and i'. The sum changes by
h(a_i, a_sigma(i')) + h(a_i', a_sigma(i)) - h(a_i, a_sigma(i))
- h(a_i', a_sigma(i')) >= 0 by Lemma 7.4 (tau_{a_i} <= tau_{a_i'} and
tau_{a_sigma(i)} <= tau_{a_sigma(i')}). The new permutation agrees with
i -> L+1-i on 1..i. Induct. QED

**Lemma 7.6 (the number M(mu)).** Let L >= 1 be admissible and let
a_1, ..., a_L be the letters of K, each k repeated L mu_k times, listed
in the order by t/s that defines q. Then
M(mu) = (1/L) sum_{i=1..L} h(a_i, a_{L+1-i}), and M(mu) does not depend
on how ties in t/s are broken.

*Proof.* q(u) = a_i for u in ((i-1)/L, i/L], and for u in the open
interval, 1-u lies in ((L-i)/L, (L-i+1)/L), so q(1-u) = a_{L+1-i}. This
gives the formula. For the second claim write D_k = s_k diag(1, x_k) with
x_k = t_k/s_k. Then h(k,l) = (log_2 s_k + log_2 s_l)/2 + h0(x_k,x_l),
where h0 depends only on the two ratios. So M(mu) = sum_k mu_k log_2 s_k
+ int_0^1 h0(x_q(u), x_q(1-u)) du, and u -> x_q(u) does not depend on
the order among letters with equal ratio. QED

*Proof that rate(w) <= M(mu) when det M < 0.* Let w have frequencies mu
and length L >= 1, and let a_1..a_L be as in Lemma 7.6. Choose a bijection r
from positions to {1..L} with l_i = a_{r(i)}. Then
(l_i, l_{i+1}) = (a_j, a_sigma(j)) for j = r(i) and the permutation
sigma = r o (shift) o r^{-1}. By Lemmas 7.3, 7.5 and 7.6,
L rate(w) <= sum_j h(a_j, a_sigma(j)) <= sum_j h(a_j, a_{L+1-j})
= L M(mu). QED

**7.4 Long words.**

**Lemma 7.7 (blocks).** There is a constant chi >= 1, depending only on
M and K, such that for all J >= 1 and all words B_1, ..., B_J over K,
each of length at least 2,

    | ln rho(P(B_1 B_2 ... B_J)) - sum_{i=1..J} ln rho(P(B_i)) | <= 2 J ln chi.

*Proof.* Every N_k is of the type of M. Let chi be the largest value of
max(Y)/min(Y) over the finitely many products Y = N_k N_l, which are
positive (Fact 0.4). Let X be a product of at least two matrices N_k.
Write X = X' Y with Y a product of two of them and X' a product of the
others (the identity if there are none); X' has no zero row (Fact 0.4).
With rho_i = sum_l X'_il > 0 we get
min(Y) rho_i <= X_ij <= max(Y) rho_i, so two entries of X in the same
row differ by a factor at most chi. Writing X = Y'' X'' in the same way
shows that two entries in the same column differ by a factor at most
chi. Hence X is positive and max(X) <= chi^2 min(X).

For positive matrices X_1, X_2 we have
min(X_1 X_2) >= 2 min(X_1) min(X_2) and
max(X_1 X_2) <= 2 max(X_1) max(X_2). By induction, with X_i = P(B_i) and
X = P(B_1...B_J) = X_J X_{J-1} ... X_1,
2^{J-1} prod min(X_i) <= min(X) and max(X) <= 2^{J-1} prod max(X_i).
Using Fact 0.1 (2 min <= rho <= 2 max) for X and for each X_i:

    rho(X) >= 2 min(X) >= 2^J prod min(X_i) >= 2^J chi^{-2J} prod max(X_i)
           >= chi^{-2J} prod rho(X_i),
    rho(X) <= 2 max(X) <= 2^J prod max(X_i) <= 2^J chi^{2J} prod min(X_i)
           <= chi^{2J} prod rho(X_i).   QED

Write mu_k = m_k/n_k in lowest terms with n_k >= 1. For an integer L >= 1,
L mu_k is an integer exactly when n_k divides L, so the admissible lengths
are the positive multiples of L0 := lcm of the n_k. Hence L0 >= 1 is itself
admissible, and it is the least admissible length. For an admissible L
let a_1..a_L be as in Lemma 7.6.

*The block word.* For admissible L >= 2 L0 let w_blk(L) be the
concatenation, over k in K, of the constant words k^{L mu_k}. Each block
has length L mu_k >= 2 and rho(P(k^n)) = rho(N_k)^n. By Lemma 7.7,

    | L rate(w_blk(L)) - L m(mu) | <= 2 |K| log_2 chi.                 (7.4)

*The pair word.* For admissible L >= 2 form the pairs
(a_i, a_{L+1-i}), 1 <= i <= floor(L/2). If L is even, let w_pair(L) be
the concatenation, over the distinct pairs (k,l) that occur, of the
words (k l)^{n_kl}, where n_kl is the number of i with
(a_i, a_{L+1-i}) = (k,l). If L is odd (so L >= 3), do the same with the
pairs for i <= (L-3)/2 and append the three-letter block
(a_{(L-1)/2}, a_{(L+3)/2}, a_{(L+1)/2}). Every a_i is used exactly once,
so w_pair(L) has frequencies mu. Its blocks have length >= 2, there are
at most |K|^2 + 1 of them, and
rho(P((k l)^n)) = rho(N_l N_k)^n = 2^{2 n h(k,l)}. Let G3 be the largest
value of | log_2 rho(N_c N_l N_k) - 2 h(k,l) - r_c | over k, l, c in K.
By Lemma 7.6, L M(mu) = 2 sum_{i <= floor(L/2)} h(a_i,a_{L+1-i})
(+ r_c for the middle letter c if L is odd, since h(c,c) = r_c). So by
Lemma 7.7,

    | L rate(w_pair(L)) - L M(mu) | <= 2 (|K|^2 + 1) log_2 chi + G3.    (7.5)

*The mixed word.* For integers n1, n2 >= 2 let
w_mix(n1,n2) = w_blk(L0 n1) w_pair(L0 n2), of length L = L0 (n1 + n2)
and frequencies mu. All its blocks have length >= 2, so Lemma 7.7 gives,
with C0 = 2 (|K|^2 + |K| + 1) log_2 chi + G3,

    | L rate(w_mix(n1,n2)) - L0 n1 m(mu) - L0 n2 M(mu) | <= C0.         (7.6)

**Proof of Part C(i).** Let det M < 0. The inequalities
m(mu) <= rate(w) <= M(mu) and the strictness statement are 7.2 and 7.3.
Let Lim be the set of real x for which there are words w_j with
frequencies mu, lengths tending to infinity, and rate(w_j) -> x. Then
Lim is contained in [m(mu), M(mu)]. Conversely, given t in [0,1] choose
integers n1(j), n2(j) >= 2 with n1(j) + n2(j) -> infinity and
n1(j)/(n1(j)+n2(j)) -> t. (For t in (0,1) take n1(j) = floor(t j), n2(j) = j - n1(j) for large j;
for t = 0 take n1(j) = 2, n2(j) = j; for t = 1 take n1(j) = j,
n2(j) = 2.) By (7.6), rate(w_mix(n1(j),n2(j))) ->
t m(mu) + (1-t) M(mu). So Lim = [m(mu), M(mu)].

The criteria. By Theorem B a word is realizable if and only if
rho(P) < 1, that is rate < 0, and rate = 0 never happens (Lemma 6.3).
If m(mu) >= 0 then rate(w) >= 0 for every word with frequencies mu, so
none is realizable. If M(mu) <= 0 then rate(w) <= 0, hence rate(w) < 0,
for every such word of length L >= 1, so all of these are realizable. If m(mu) < 0 < M(mu), then
by (7.4) and (7.5), for every admissible L larger than a bound depending
only on M, K and mu, rate(w_blk(L)) < 0 and rate(w_pair(L)) > 0: the
first word is realizable and the second is not.

*Remark (the condition L >= 1 in (i)).* Take B2 with (a,b) = (2,1),
K = {2} and mu_2 = 1. Then det M = -1 and
M(mu) = m(mu) = r_2 = log_2((1 + sqrt(5))/4) < 0, and the words with
frequencies mu and length L >= 1 are the constant words 2^L. Each of them is
realizable: x_i = 1 for all i is a closed lap for c = 1, since
4 = 2 + 1 + 1. The empty word also contains the letter 2 exactly 0 mu_2
times, but no closed lap has length 0. So the criterion for M(mu) <= 0 is a
statement about nonempty words.

**Proof of Part C(ii).** Let det M > 0. The inequality rate(w) <= m(mu)
and the strictness statement are 7.2. So every limit of rates is
<= m(mu), and by (7.4) the words w_blk(L) have rates tending to m(mu):
m(mu) is the supremum (indeed the maximum) of the limits. If
m(mu) <= 0 then every word with frequencies mu, of every length L >= 1, has
rate <= 0, hence < 0 (Lemma 6.3), and is realizable. If m(mu) > 0 then
by (7.4), rate(w_blk(L)) > 0 for every large admissible L, and these
words are not realizable. This completes Part C. QED

*Remark (the condition L >= 1 in (ii)).* Take B1 with M = [[2,1],[1,2]],
c0 = f0 = 1, K = {(2,2)} and weight 1. Then det M = 3 and
m(mu) = log_2(3/4) < 0, and the words with frequencies mu and length L >= 1
are the constant words (2,2)^L. Each of them is realizable, by the closed lap
x_i = y_i = 1 for the offsets c = f = 1, since 4 = 2 + 1 + 1. Again the empty
word has the right letter counts but is not the word of a closed lap, so
"every length" means every length L >= 1.

## 8. Proof of Part D

Family B2: M = [[a,b],[1,0]], a,b >= 1, a+b odd, det M = -b < 0, and
N_k = D_k M = [[a 2^-k, b 2^-k],[1,0]]. Its characteristic polynomial is
lambda^2 - a 2^-k lambda - b 2^-k, so by Fact 0.1
rho(N_k) = 2^{-k-1} (a + sqrt(a^2 + 4 b 2^k)) and

    r_k = log_2 ( a + sqrt(a^2 + 4 b 2^k) ) - k - 1.

Use this formula to define r(x) for every real x, and put
s(x) = sqrt(a^2 + 4 b 2^x). Since 4 b 2^x = (s - a)(s + a),

    r'(x) = 2 b 2^x / ( s (a + s) ) - 1 = (s - a)/(2s) - 1 = -1/2 - a/(2 s(x)).

So r' < 0, and r' is strictly increasing because s is. Thus r is
strictly decreasing and strictly convex. r(x) = 0 means that 1 is the
larger root of lambda^2 - a 2^-x lambda - b 2^-x. The product of the two
roots is -b 2^-x < 0, so 1 is the larger root as soon as it is a root,
that is when 1 - a 2^-x - b 2^-x = 0, that is x = x0 := log_2(a+b). Since
a + b >= 3 is odd, it is not a power of 2, so with j = floor(x0) we have
1 <= j < x0 < j+1 and r_j > 0 > r_{j+1}. Let

    lin(x) = r_j + (x - j)(r_{j+1} - r_j)

be the line through (j, r_j) and (j+1, r_{j+1}). It is strictly
decreasing and vanishes exactly at theta(a,b) = j + r_j/(r_j - r_{j+1}),
which lies in (j, j+1). Put sl = r_{j+1} - r_j, the slope of lin. Since
r' is increasing, the mean value theorem gives r(x) - r_{j+1} >=
(x - j - 1) sl for x >= j+1 (the mean slope of r on [j+1,x] is at least
the mean slope on [j,j+1]) and r_j - r(x) <= (j - x) sl for x <= j. Both
say r(x) >= lin(x). So r(x) >= lin(x) for every real x outside the open
interval (j, j+1), in particular r_k >= lin(k) for every integer k >= 1.

**The floor.** Let c be a positive odd integer and let positive odd
integers x_i (i in Z/L) form a cycle of
x_{n+1} = odd(a x_n + b x_{n-1} + c), with halving word w = (w_1..w_L)
and S = sum w_i. This is a closed lap for the offset N c0 with N = c and
c0 = 1, so w is realizable and rho(P(w)) < 1 by Theorem B, that is
rate(w) < 0. Let K be the set of letters of w and mu its frequency
vector. By Part C(i) (the inequality m(mu) <= rate(w), proved in 7.2),

    0 > rate(w) >= m(mu) = (1/L) sum_i r_{w_i} >= (1/L) sum_i lin(w_i)
      = lin(S/L),

because lin is affine. Since lin is strictly decreasing with
lin(theta(a,b)) = 0, this gives S/L > theta(a,b).

**Sharpness.** Let e > 0. Put t* = r_j/(r_j - r_{j+1}) in (0,1) and
choose a rational t with t* < t < min(1, t* + e). Let K = {j, j+1} and
mu = (1 - t, t). Then m(mu) = (1-t) r_j + t r_{j+1} = lin(j + t) < 0. By
(7.4), for every large admissible L the word w = j^{L(1-t)} (j+1)^{Lt}
has rate(w) < 0, so it is realizable (Theorem B): there are a positive
odd N and a closed lap of positive odd integers for the offset c = N
with halving word w. It is a cycle of the recurrence for c = N, and
S/L = j + t < theta(a,b) + e. (If the lap repeats a shorter cycle, that
cycle has the same S/L.) So no constant larger than theta(a,b) is a
lower bound of S/L for all positive odd c. This completes Part D. QED

## 9. What is not claimed

Nothing is claimed here about the minimum of R or Z, about cyclic products
of matrices larger than 2 by 2, or about classifying realizable words
for a prescribed value of the multiplier N in Part B.

## 10. What the external script computes

No step above uses the program. It evaluates the statements on finitely many
examples and proves none of them in general. Unless "double precision" is
said below, it computes with integers, with fractions, or with integer
enclosures of square roots to about 160 bits; there an equality of two
spectral radii means only that their enclosures overlap.

- `cycles` (Lemmas 4.1 and 4.2): the rules for C- and C+ give Hamiltonian
  cycles for 3 <= n <= 60, and for n = 6 the two cycles named in the
  statement.
- `part_a`, `four_letter` (Section 5): for random M and D_i with
  3 <= n <= 7, the trace Z over all cyclic orders is largest at C- or C+, or
  constant if det M = 0. The same comparison for R is also made in double
  precision, with relative tolerance 10^-12; by Lemma 1.2(b) it follows from
  the one for Z. The four-letter identity is expanded as a polynomial
  identity.
- `exchanges` (Section 4): the reversals in the proofs of Lemmas 4.1 and 4.2,
  carried out on cycles with 3 <= n <= 14.
- `variational` (Sections 2 and 3): Proposition 2.1 and the mixed derivative
  of Lemma 3.2 in double precision; only the algebraic step before (3.1) is
  computed with fractions.
- `realizable`, `one_ordering` (Section 6): Theorem B on words of length 1 to
  5, with the laps written out, and on multisets of 3 to 6 letters.
- `short_words` (7.2 and 7.3): the inequalities for rate(w) on all orderings
  of some multisets of 1 to 8 letters.
- `long_words` (7.4): in double precision, the submodularity of h (Lemma 7.4)
  and the rates of words of length 405 to 427. Each kind of word is compared
  with its own bound: w_blk(L) with 2 |K| log_2 chi / L from (7.4), w_pair(L)
  with (2 (|K|^2 + 1) log_2 chi + G3)/L from (7.5), and w_mix(n1,n2) with
  C0/L from (7.6). The deviation has to be at most the smaller of this bound
  and 0.02, plus 10^-9 for rounding. The number 0.02 is a choice of the
  program for these examples and is not a claim of Section 7. The rates are
  also compared with m(mu) and, if det M < 0, with M(mu). In the examples that
  double precision places at det M < 0 and m(mu) < 0 < M(mu), the integer
  criterion of Theorem B then shows that w_blk(L) is realizable and w_pair(L)
  is not, for four lengths L. In those with det M > 0 it agrees with the sign
  of m(mu) on w_blk(L).
- `floor`, `floor_direct` (Section 8): no word up to a given length with
  S/L <= theta(a,b) satisfies the criterion of Theorem B, cycles found by
  running the recurrence lie above theta(a,b), and no violation of
  r_k >= lin(k) is found for 1 <= k <= 24. In double precision, some realizable words of length 400
  have S/L within 0.012 of theta(a,b).

Each of these computations is also run with one or two wrong inputs, for
example with C- and C+ exchanged, and has to fail there. This shows that it
can fail, not that every single comparison in it can.
