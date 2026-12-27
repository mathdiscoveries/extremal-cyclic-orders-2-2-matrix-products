"""Evaluate the examples and the table of floors of the paper."""

# Standard Library
import math
from collections import Counter
from fractions import Fraction
from itertools import permutations

# First Party
from ouropen_emit import Emitter


def times(x, y):
    """Product of two 2 by 2 matrices stored as (x11, x12, x21, x22)."""
    return (x[0] * y[0] + x[1] * y[2], x[0] * y[1] + x[1] * y[3],
            x[2] * y[0] + x[3] * y[2], x[2] * y[1] + x[3] * y[3])


def word_matrix(word, a, b):
    """P(w) = D_L M ... D_1 M for the recurrence, as exact fractions."""
    out = (Fraction(1), Fraction(0), Fraction(0), Fraction(1))
    for k in word:
        out = times((Fraction(a, 2**k), Fraction(b, 2**k), 1, 0), out)
    return out


def radius(x):
    """Spectral radius of a nonnegative 2 by 2 matrix."""
    trace, det = x[0] + x[3], x[0] * x[3] - x[1] * x[2]
    return (float(trace) + math.sqrt(trace * trace - 4 * det)) / 2


def realizable(word, a, b):
    """The integer test tr Q < 2^S + (det M)^L and |det M|^L < 2^S."""
    x, total, size = word_matrix(word, a, b), sum(word), len(word)
    trace = (x[0] + x[3]) * 2**total
    return trace < 2**total + (-b)**size and b**size < 2**total


def lap(word, a, b):
    """The solution of the lap equations for the offset 1."""
    p = word_matrix(word, a, b)
    v = (Fraction(0), Fraction(0))
    for k in word:
        v = ((a * v[0] + b * v[1] + 1) / 2**k, v[0])
    det = (1 - p[0]) * (1 - p[3]) - p[1] * p[2]
    z = (((1 - p[3]) * v[0] + p[1] * v[1]) / det,
         (p[2] * v[0] + (1 - p[0]) * v[1]) / det)
    out = []
    for k in word:
        out.append(z[0])
        z = ((a * z[0] + b * z[1] + 1) / 2**k, z[0])
    return out


def closes(states, word, a, b, c):
    """Run the recurrence once around and compare states and halvings."""
    for i, k in enumerate(word):
        value = a * states[i] + b * states[i - 1] + c
        power = (value & -value).bit_length() - 1
        if (power, value >> power) != (k, states[(i + 1) % len(word)]):
            return False
    return True


def letter_rate(k, a, b):
    return math.log2(a + math.sqrt(a * a + 4 * b * 2**k)) - k - 1


def floor_of(a, b):
    j = (a + b).bit_length() - 1
    low, high = letter_rate(j, a, b), letter_rate(j + 1, a, b)
    return j, j + low / (low - high)


def minus_order(letters):
    """The sorted letters along the cycle C-, by the definition of C-."""
    n, low = len(letters), sorted(letters)
    near = {i: [] for i in range(1, n + 1)}
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            if (i + j in (n, n + 2) or (i, j) == (1, n)
                    or (n % 2 == 0 and (i, j) == (n // 2, n // 2 + 1))):
                near[i].append(j)
                near[j].append(i)
    path = [1, near[1][0]]
    while len(path) < n:
        path.append(next(x for x in near[path[-1]] if x != path[-2]))
    return tuple(low[i - 1] for i in path)


def least_turn(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def necklaces(ones, size):
    """Words in 1 and 3 up to rotation, by growing prenecklaces."""
    out = []

    def grow(word, period):
        if len(word) == size:
            if size % period == 0 and word.count(1) == ones:
                out.append(tuple(word))
            return
        back = word[-period] if word else 1
        for x in (1, 3):
            if x >= back:
                grow(word + [x], period if x == back else len(word) + 1)

    grow([], 1)
    return out


def cut(x, digits):
    """Decimal text of a positive x, cut and not rounded."""
    return f'{math.floor(x * 10**digits) / 10**digits:.{digits}f}'


def main():
    out = Emitter()

    out.emit('logThree', cut(math.log2(3), 4), note='log2(3), cut')
    out.emit('thetaTwoOne', cut(floor_of(2, 1)[1], 4),
             note='theta(2,1), cut')
    out.emit('longRatio', cut(59 / 36, 4), note='59/36, cut')
    out.check('long cycle', 59 / 36 > floor_of(2, 1)[1])

    one, two, three = (letter_rate(k, 2, 1) for k in (1, 2, 3))
    out.check('third rate', abs(three + 1) < 1e-12)
    out.emit('rOne', f'{one:.4f}', note='r_1 for a = 2, b = 1')
    out.emit('rTwo', f'{two:.4f}', note='r_2 for a = 2, b = 1')

    rows = []
    for a, b in ((2, 1), (1, 2), (3, 2), (2, 3), (4, 1), (1, 4), (6, 1),
                 (1, 6), (5, 4)):
        j, theta = floor_of(a, b)
        out.check(f'floor {a} {b}', j < math.log2(a + b) < theta < j + 1)
        rows.append(rf'${a}$ & ${b}$ & ${j}$ & ${math.log2(a + b):.4f}$ '
                    rf'& ${theta:.4f}$ \\')
    out.emit_table('floors', '\n'.join(rows))

    words = sorted({least_turn(w) for w in permutations((1, 1, 1, 2, 2, 3))})
    values = {w: radius(word_matrix(w, 2, 1)) for w in words}
    top = least_turn(minus_order((1, 1, 1, 2, 2, 3)))
    low = min(values, key=values.get)
    out.check('C- is largest', max(values.values()) == values[top])
    out.check('test and radius',
              all(realizable(w, 2, 1) == (r < 1) for w, r in values.items()))
    out.emit('sixRatio', str(Fraction(10, 6)), note='S/L of 1,1,1,2,2,3')
    out.emit('sixCount', str(len(words)), note='Orderings up to rotation')
    out.emit('sixValues', str(len({round(r, 9) for r in values.values()})),
             note='Different spectral radii')
    out.emit('sixMin', f'{values[low]:.4f}', note='Least spectral radius')
    out.emit('sixMax', f'{values[top]:.4f}', note='Largest spectral radius')
    out.emit('sixMinWord', ','.join(map(str, low)), note='A word with it')
    out.emit('sixMaxWord', ','.join(map(str, top)), note='Word along C-')
    other = {least_turn(w) for w in permutations((1, 1, 2, 2, 2, 3))}
    most = max(radius(word_matrix(w, 2, 1)) for w in other)
    out.check('other letters', most < 1)
    out.emit('sixOther', f'{most:.4f}', note='Largest for 1,1,2,2,2,3')

    word = (1, 2, 2)
    states = [3 * x for x in lap(word, 2, 1)]
    out.check('lap', all(x.denominator == 1 for x in states))
    states = [int(x) for x in states]
    out.check('lap closes', closes(states, word, 2, 1, 3), str(states))
    out.emit('lapStates', ','.join(map(str, states)), note='Cycle for c = 3')
    for word in {least_turn(w) for w in permutations((1, 1, 2, 2, 2))}:
        out.check(f'negative {word}', max(lap(word, 2, 1)) < 0)
    out.check('ratio above the floor', 8 / 5 > floor_of(2, 1)[1])
    out.emit('lowRatio', str(8 / 5), note='S/L of 1,1,2,2,2')

    pair = math.log2(radius(word_matrix((1, 3), 2, 1))) / 2
    mean, upper = (2 * one + three) / 3, (one + 2 * pair) / 3
    words = necklaces(12, 18)
    rates = {w: math.log2(radius(word_matrix(w, 2, 1))) / 18 for w in words}
    count = Counter(realizable(w, 2, 1) for w in words)
    out.check('necklaces', len(set(map(least_turn, words))) == len(words)
              == 1038, str(len(words)))
    out.check('bounds', all(mean <= r <= upper + 1e-12
                            for r in rates.values()))
    out.check('signs', all(realizable(w, 2, 1) == (r < 0)
                           for w, r in rates.items()))
    out.emit('rateLow', f'{mean:.4f}', note='m(mu)')
    out.emit('rateHigh', f'{upper:.4f}', note='M(mu)')
    out.emit('ratesLength', '18', note='Length of the listed words')
    out.emit('ratesWords', str(len(words)), note='Words of length 18')
    out.emit('ratesReal', str(count[True]), note='Realizable ones')
    out.emit('ratesMin', f'{min(rates.values()):.4f}', note='Least rate')
    out.emit('ratesMax', f'{max(rates.values()):.4f}', note='Largest rate')
    print(rows, values, states, mean, upper, count, sep='\n')
    out.save()


if __name__ == '__main__':
    main()
