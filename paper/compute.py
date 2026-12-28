"""Evaluate the examples and the table of floors of the paper."""

# Standard Library
import math
from collections import Counter
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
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


def log_two(x):
    return Decimal(x).ln() / Decimal(2).ln()


def letter_rate(k, a, b):
    root = Decimal(a * a + 4 * b * 2**k).sqrt()
    return log_two(a + root) - k - 1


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
    """Round toward minus infinity, including for negative endpoints."""
    unit = Decimal(1).scaleb(-digits)
    return str(x.quantize(unit, rounding=ROUND_FLOOR))


def main():
    with localcontext() as ctx:
        ctx.prec = 60
        compute()


def compute():
    out = Emitter()

    out.emit('logThree', cut(log_two(3), 4), note='log2(3), cut')
    out.emit('thetaTwoOne', cut(floor_of(2, 1)[1], 4),
             note='theta(2,1), cut')
    out.emit('longRatio', cut(Decimal(59) / 36, 4), note='59/36, cut')
    out.check('long cycle', 59 / 36 > floor_of(2, 1)[1])
    test_word = (2,) * 56 + (3,) * 242
    test_mean = Fraction(sum(test_word), len(test_word))
    theta = floor_of(6, 1)[1]
    shown = Decimal(cut(theta, 4))
    out.check('cycle near the floor', realizable(test_word, 6, 1)
              and shown <= theta < test_mean < shown + Decimal('0.0001'))

    one, two, three = (letter_rate(k, 2, 1) for k in (1, 2, 3))
    out.check('third rate', abs(three + 1) < Decimal('1e-50'))
    out.emit('rOne', f'{one:.4f}', note='r_1 for a = 2, b = 1')
    out.emit('rTwo', f'{two:.4f}', note='r_2 for a = 2, b = 1')

    rows = []
    for a, b in ((2, 1), (1, 2), (3, 2), (2, 3), (4, 1), (1, 4), (6, 1),
                 (1, 6), (5, 4)):
        j, theta = floor_of(a, b)
        log_sum = log_two(a + b)
        out.check(f'floor {a} {b}', j < log_sum < theta < j + 1)
        for lower in (log_sum, theta):
            shown = Decimal(cut(lower, 4))
            out.check(f'rounded down {a} {b} {shown}',
                      shown <= lower < shown + Decimal('0.0001'))
        rows.append(rf'${a}$ & ${b}$ & ${j}$ & ${cut(log_sum, 4)}$ '
                    rf'& ${cut(theta, 4)}$ \\')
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

    x = word_matrix((1, 3), 2, 1)
    trace = x[0] + x[3]
    det = x[0] * x[3] - x[1] * x[2]
    trace = Decimal(trace.numerator) / trace.denominator
    det = Decimal(det.numerator) / det.denominator
    pair = log_two((trace + (trace**2 - 4 * det).sqrt()) / 2) / 2
    mean, upper = (2 * one + three) / 3, (one + 2 * pair) / 3
    length = 18
    words = necklaces(2 * length // 3, length)
    out.check('word lengths', all(len(w) == length for w in words))
    rates = {w: math.log2(radius(word_matrix(w, 2, 1))) / length
             for w in words}
    count = Counter(realizable(w, 2, 1) for w in words)
    out.check('necklaces', len(set(map(least_turn, words))) == len(words)
              == 1038, str(len(words)))
    out.check('bounds', all(float(mean) <= r <= float(upper) + 1e-12
                            for r in rates.values()))
    out.check('signs', all(realizable(w, 2, 1) == (r < 0)
                           for w, r in rates.items()))
    left = cut(mean, 4)
    right = str(upper.quantize(Decimal('0.0001'), rounding=ROUND_CEILING))
    out.check('outward endpoints', Decimal(left) <= mean < 0 < upper
              <= Decimal(right))
    out.emit('rateLow', left, note='m(mu) rounded down')
    out.emit('rateHigh', right, note='M(mu) rounded up')
    out.emit('ratesLength', str(length), note='Chosen word length')
    out.emit('ratesWords', str(len(words)), note=f'Words of length {length}')
    out.emit('ratesReal', str(count[True]), note='Realizable ones')
    out.emit('ratesMin', f'{min(rates.values()):.4f}', note='Least rate')
    out.emit('ratesMax', f'{max(rates.values()):.4f}', note='Largest rate')
    print(rows, values, states, mean, upper, count, sep='\n')
    out.save()


if __name__ == '__main__':
    main()
