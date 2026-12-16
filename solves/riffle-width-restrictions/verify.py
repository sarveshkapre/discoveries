"""Exact decompositions for Rossman's identity tensor. Python standard library only."""
from fractions import Fraction
from functools import cache
from itertools import product
from operator import add, mul, neg


class Rational:
    add = staticmethod(add)
    mul = staticmethod(mul)
    neg = staticmethod(neg)
    inv = staticmethod(lambda x: Fraction(1, x))
    name = "Q"


class BinaryExtension:
    """Polynomial basis in F2[x], reduced modulo the supplied irreducible."""
    def __init__(self, modulus):
        self.modulus = modulus
        self.m = modulus.bit_length() - 1
        self.name = f"F{2**self.m} -> F2"

    def add(self, x, y):
        return x ^ y

    def neg(self, x):
        return x

    def mul(self, x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            y >>= 1
            x <<= 1
            if x >> self.m:
                x ^= self.modulus
        return result

    def inv(self, x):
        return next(y for y in range(1, 2**self.m) if self.mul(x, y) == 1)


class Expansion:
    def __init__(self, field, s, k, t):
        self.f = field
        self.s, self.k, self.t = s, k, t
        self.L = 1 + k*(s-1)
        self.E = 1 + t*(s-1)*k*(k-1)//2
        self.alpha = tuple(range(s))
        self.x = tuple(range(self.L))
        self.eps = tuple(range(1, self.E+1))
        self.symbols = tuple(product(range(s), repeat=t))
        if isinstance(field, BinaryExtension):
            assert max(self.L, self.E+1) <= 2**field.m

    def product(self, xs):
        value = 1
        for x in xs:
            value = self.f.mul(value, x)
        return value

    @cache
    def lagrange(self, nodes, i, y):
        f = self.f
        sub = lambda a, b: f.add(a, f.neg(b))
        numerator = self.product(sub(y, x) for j, x in enumerate(nodes) if i != j)
        denominator = self.product(sub(nodes[i], x) for j, x in enumerate(nodes) if i != j)
        return f.mul(numerator, f.inv(denominator))

    def address(self, e, b):
        value = 0
        for digit in reversed(b):
            value = self.f.add(self.alpha[digit], self.f.mul(e, value))
        return value

    @cache
    def input_factor(self, e, u, prefix, a):
        f = self.f
        denom = self.product(e for _ in prefix)
        arg = f.mul(f.add(self.x[u], f.neg(self.address(e, prefix))), f.inv(denom))
        return self.lagrange(self.alpha, a, arg)

    @cache
    def output_factor(self, e, u, b):
        return self.lagrange(self.x, u, self.address(e, b))

    def factors(self, j, nodes, a, b):
        e = self.eps[j]
        columns = tuple(zip(*b))
        inputs = [self.product(self.input_factor(e, u, col[:i], a[i][h])
                               for h, (u, col) in enumerate(zip(nodes, columns)))
                  for i in range(self.k)]
        decoder = self.product(self.output_factor(e, u, col) for u, col in zip(nodes, columns))
        decoder = self.f.mul(decoder, self.lagrange(self.eps, j, 0))
        return inputs, decoder

    @cache
    def term(self, inputs, decoder, descend):
        if not descend:
            return self.product((*inputs, decoder))
        # Explicitly expand m^k base-field terms. Each separate input factor
        # supplies just its own chosen coordinate. Project the decoder to bit zero.
        m = self.f.m
        answer = 0
        for indices in product(range(m), repeat=self.k):
            if all((x >> i) & 1 for i, x in zip(indices, inputs)):
                answer ^= self.product([decoder] + [1 << i for i in indices]) & 1
        return answer

    def entry(self, a, b, omit_last=False):
        descend = isinstance(self.f, BinaryExtension)
        total = 0
        for j in range(self.E - int(omit_last)):
            for nodes in product(range(self.L), repeat=self.t):
                inputs, decoder = self.factors(j, nodes, a, b)
                total = self.f.add(total, self.term(tuple(inputs), decoder, descend))
        return total


def check(field, s, k, t):
    construction = Expansion(field, s, k, t)
    tuples = list(product(construction.symbols, repeat=k))
    positives = negatives = 0
    for a, b in product(tuples, repeat=2):
        actual = construction.entry(a, b)
        assert actual == int(a == b), (field.name, a, b, actual)
        if a == b:
            positives += 1
        else:
            negatives += 1
    width = construction.E * construction.L**t
    if isinstance(field, BinaryExtension):
        width *= field.m**k
    print(f"{field.name}: s={s} k={k} t={t}, width={width}, "
          f"{positives} positive and {negatives} zero entries verified", flush=True)
    return construction


if __name__ == "__main__":
    binary = check(Rational(), 2, 3, 1)
    check(Rational(), 3, 2, 1)
    check(Rational(), 2, 2, 2)
    check(BinaryExtension(0b111), 2, 2, 1)
    check(BinaryExtension(0b1011), 2, 3, 1)
    check(BinaryExtension(0b1011), 2, 2, 2)
    a = b = ((0,),)*3
    wrong = binary.entry(a, b, omit_last=True)
    assert wrong != 1
    print(f"Removing the last interpolation weight changes a diagonal entry from 1 to {wrong}.")
    # A finite consequence with an actual saving over the independent-index expansion.
    k = 10
    width = (k+1) * (1+k*(k-1)//2)
    assert width == 506 < 2**k
    print(f"Written bound at n=2, k=10: {width} terms versus {2**k} independent indices.")
    s, t = 64, 4
    assert s**t == 2**24
    width = (1 + t*(s-1)) * (2*s-1)**t
    assert width == 65_816_594_173 < 3**24
    print(f"Two-block bound at n=2^24: {width:,} versus the prior upper bound of {3**24:,}.")
