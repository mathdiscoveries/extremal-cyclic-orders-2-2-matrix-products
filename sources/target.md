# Target statement

## Definitions and conventions

Order a finite list of matrices D_i M around a circle, where M is a fixed nonnegative 2 by 2 matrix and the D_i are positive diagonal matrices. The statement asks which cyclic order makes the product largest, and applies the answer to integer maps that divide out powers of 2.

General conventions. diag(s,t) is the 2 by 2 diagonal matrix with entries s,t. For a square matrix X, rho(X) is its spectral radius (the largest absolute value of an eigenvalue), tr X its trace and det X its determinant. I is the identity matrix and log_2 the logarithm to base 2. For a positive integer N, odd(N) is N divided by the largest power of 2 dividing N. A cyclic arrangement g of 1..n lists each of 1..n once around a circle, g(1),...,g(n), with g(n) next to g(1). It is identified with its rotations and its reversal, so it is a Hamiltonian cycle on 1..n, given by its pairs of neighbours. For n = 6 the two cycles named in the statement are C- = 1,6,2,4,3,5 and C+ = 1,3,5,6,4,2. "Maximal at a cycle" means that no other cyclic arrangement gives a larger value; other arrangements may tie. In the four-letter identity, Z(a,b,a,b) is the trace of D_a M D_b M D_a M D_b M and Z(a,a,b,b) is the trace of D_a M D_a M D_b M D_b M, with D_a = diag(s_a,t_a) and D_b = diag(s_b,t_b), all four entries positive.

Closed laps. Fix one of the maps B1 or B2 of the statement with its integer coefficients and its offsets (c and f in B1, c in B2). A closed lap of length L >= 1 is a sequence of states indexed by i modulo L in which the map sends state i to state i+1. Its length need not be its least period. In B1 the state is a pair (x_i,y_i) of positive odd integers and the lap equations are 2^{w_i} x_{i+1} = a x_i + b y_i + c and 2^{v_i} y_{i+1} = e x_i + d y_i + f. In B2 the x_i are positive odd integers, the state is (x_i,x_{i-1}), and the equations are 2^{w_i} x_{i+1} = a x_i + b x_{i-1} + c. The halving word of the lap is the sequence of letters (w_i,v_i) in B1, or w_i in B2, for i = 1,...,L. The total number of halvings S is the sum of all w_i + v_i in B1 and the sum of all w_i in B2. The base offsets are the integers c0 and f0 in B1 and c0 = 1 in B2; the actual offsets are c = N c0 and f = N f0 in B1 and c = N in B2, where N is a positive odd integer that may depend on the word. For a word l_1,...,l_L the product in time order from right to left is P = D_{l_L} M ... D_{l_2} M D_{l_1} M, and P(w) denotes this matrix for the word w. An ordering of a multiset of letters is a word that uses each letter with its multiplicity. The ordering C- or C+ is the cyclic word obtained by numbering the L letters 1..L with t/s nondecreasing and placing them along that cycle with n = L.

Ranking, frequencies and rates. The ratio t/s of a letter is the ratio of the second to the first diagonal entry of its matrix D: 2^{w-v} for (w,v) in B1 and 2^w in B2. Ties in the ranking are broken arbitrarily. In the part on long words, K is a finite nonempty set of letters, mu gives each k in K a positive rational weight mu_k with total 1, D_k is the diagonal matrix of the letter k, and k,l range over K. The quantile function q(u), for 0 < u <= 1, is the first letter, in the order by t/s, at which the cumulative weight reaches u. The integrand h(q(u),q(1-u)) is a step function, so M(mu) is a finite sum. M(mu), always written with its argument, is a real number, while M alone is the matrix. A length L is admissible if every L mu_k is an integer. "Frequencies exactly mu" means that each letter k occurs L mu_k times. A limit of rate(w) as L -> infinity is a real number to which rate(w_i) converges for some sequence of words w_i with frequencies exactly mu and lengths tending to infinity. "At every large admissible L" means at every admissible L above a bound that depends only on M, K and mu.

The last part concerns B2 only. There r_k = log_2 rho(D_k M) for the letter k, that is, r_k = log_2(a + sqrt(a^2 + 4b 2^k)) - k - 1, and j is the integer part of log_2(a+b). A cycle of the recurrence is a closed lap for the given c, L is its length and S its total number of halvings.

## Statement

### Part A

PART A (the sign of one determinant decides the extremal order). Let M = [[alpha,beta],[gamma,delta]] be any real matrix with nonnegative entries, let n >= 3, and let D_i = diag(s_i,t_i), i = 1..n, have positive entries and be numbered so that t_1/s_1 <= ... <= t_n/s_n. For a cyclic arrangement g of 1..n put R(g) = rho(D_{g(1)} M D_{g(2)} M ... D_{g(n)} M), and let Z(g) be the trace of the same product.
(i) If det M < 0, then R and Z are both maximal at the cycle C- in which i < j are neighbours exactly when i+j = n, or i+j = n+2, or {i,j} = {1,n}, or (n even) {i,j} = {n/2,n/2+1}.
(ii) If det M > 0, then R and Z are both maximal at the cycle C+ = 1,3,5,...,6,4,2, in which i < j are neighbours exactly when j-i = 2, or {i,j} = {1,2}, or {i,j} = {n-1,n}.
(iii) If det M = 0, then R and Z do not depend on g.
The sign condition is exact. For two matrices D_a, D_b, each used twice, Z(a,b,a,b) - Z(a,a,b,b) = -det(M) beta gamma (s_a t_b - s_b t_a)^2. So when beta gamma > 0 and t_a/s_a != t_b/s_b, each of the two orders fails strictly on the other side of det M = 0.

### Part B

PART B (coupled halving maps and the second-order recurrence). Consider two families.
(B1) x' = odd(a x + b y + c), y' = odd(e x + d y + f) on pairs of positive odd integers, where M = [[a,b],[e,d]] has nonnegative integer entries, b,e >= 1, (a,d) != (0,0) and det M is odd. A letter is a pair (w,v) of positive integers, the numbers of halvings in the two coordinates, and D_(w,v) = diag(2^-w,2^-v).
(B2) x_{n+1} = odd(a x_n + b x_{n-1} + c), where a,b >= 1 and a+b is odd, with M = [[a,b],[1,0]], letters w >= 1 and D_w = diag(2^-w,1).
In B1 fix integers c0,f0 >= 0, not both 0, with c0 = a+b and f0 = e+d mod 2. In B2 take c0 = 1. Call a finite word of letters realizable if it is the halving word of a closed lap of positive odd integers for the offsets N c0 (and N f0 in B1), for some positive odd N. For a word of length L >= 1 let P be the product, in time order from right to left, of the matrices D_letter M. Let S be the total number of halvings and Q = 2^S P. Then the word is realizable if and only if rho(P) < 1, and this holds if and only if both tr Q < 2^S + (det M)^L and |det M|^L < 2^S. Hence, for a multiset of L >= 3 letters ranked by t/s, every ordering is realizable if and only if one ordering is: the ordering C- if det M < 0, and the ordering C+ if det M > 0.

### Part C

PART C (long words). In either family let K be a finite set of letters and mu a rational probability vector on K with all mu_k > 0. Put r_k = log_2 rho(D_k M), h(k,l) = (1/2) log_2 rho(D_k M D_l M) and m(mu) = sum_k mu_k r_k. Let q be the quantile function of mu for the order by t/s, and M(mu) = integral_0^1 h(q(u),q(1-u)) du. For a word w of length L with letter frequencies exactly mu, write rate(w) = (1/L) log_2 rho(P(w)).
(i) If det M < 0, then m(mu) <= rate(w) <= M(mu), the left inequality is strict unless all letters of w have the same t/s, and the set of limits of rate(w) as L -> infinity is exactly [m(mu),M(mu)]. So no such word is realizable if m(mu) >= 0, every such word is realizable if M(mu) <= 0, and if m(mu) < 0 < M(mu) both kinds occur at every large admissible L.
(ii) If det M > 0, then rate(w) <= m(mu), strictly unless all letters of w have the same t/s, and m(mu) is the supremum of the limits of the rates. So every word with frequencies mu, of every length, is realizable if and only if m(mu) <= 0. If m(mu) > 0, unrealizable words occur at every large admissible L.

### Part D

PART D (sharp floor in B2). Let j = floor(log_2(a+b)) and theta(a,b) = j + r_j/(r_j - r_{j+1}). Every cycle of positive odd integers of x_{n+1} = odd(a x_n + b x_{n-1} + c), for every positive odd c, has S/L > theta(a,b), and no larger constant works for all positive odd c.
