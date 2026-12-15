"""Exact finite part of the linear-excess argument. Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def table(word):
    counts = {'': 1}
    for c in word:
        for p, n in tuple(counts.items()):
            counts[p+c] = counts.get(p+c, 0) + n
    assert sum(counts.values()) == 2**len(word)
    return counts


def single_block():
    runs = (26, 5, 3, 1, 3, 49)
    letters = 'bababa'
    src = ''.join(b*n for b,n in zip(letters, runs))
    target = 'b'*13 + 'aaabbb' + 'a'*25
    assert len(src) == 87 and len(target) == 44
    left, right = comb(26,13), comb(49,24)
    M = 220*left*right
    E = 2**12 * (2**49 + 2**26 * sum(comb(49,j) for j in range(7)))
    assert M == 144622076864813179632000
    assert E == 6737486747371831296

    good, bad = Counter(), Counter()
    tuples = 0
    for pick in product(*(range(r+1) for r in runs)):
        value = ''.join(b*j for b,j in zip(letters,pick))
        weight = prod(comb(n,j) for n,j in zip(runs,pick))
        if pick[0] >= 1 and pick[-1] >= 7:
            assert value[0]=='b' and value.endswith('a'*7)
            assert value.rstrip('a').count('a')<=6
            good[value] += weight
        else:
            bad[value] += weight
        tuples += 1
    assert tuples == 27*6*4*2*4*50
    assert sum(good.values())+sum(bad.values()) == 2**87
    assert sum(bad.values()) == E-2**12*sum(comb(49,j) for j in range(7))
    assert good[target] == M

    # Compare each word, including collisions between the two classes.
    all_words = table(src)
    assert good + bad == all_words
    assert [(v,c) for v,c in all_words.items() if c >= M] == [(target,M)]
    H = [0]*88
    for v,c in good.items():
        H[len(v)] = max(H[len(v)],c)
    t = Fraction(997,1000)
    w = [c*t**j for j,c in enumerate(H)]
    assert w[44] == M*t**44
    assert max(w[:44]+w[45:]) < w[44]
    d = Fraction(49997,50000)
    assert w[44]+E < w[44]/d and d**50 >= t
    assert (w[44]+E)**50 < M**50 * t**2199
    print('Run vectors',tuples,'source masks',sum(all_words.values()))
    print('Distinct outputs',len(all_words),'regular',len(good),'exceptional',len(bad))
    print('Unique mode',target,len(target),M)
    print('Exceptional mass',sum(bad.values()),'upper bound',E)
    print('Maximum regular count by length',H)
    print('All weighted inequalities passed in exact arithmetic.')


def core():
    word = 'aaaaabbbabbb'
    mass = Counter()
    specific = Counter()
    all_words = Counter()
    for p in product((0,1),repeat=len(word)):
        v = ''.join(c for c,i in zip(word,p) if i)
        x = v.lstrip('b').rstrip('a')
        mass[x] += 1
        all_words[v] += 1
        if x == 'aaabbb':
            specific[v] += 1
    assert all_words == table(word)
    assert specific == {'aaabbb':210, 'aaabbba':10}
    assert mass.pop('aaabbb') == 220 and max(mass.values()) == 215
    assert len(mass)==78
    print('Core masks 4096, trimmed words 79, largest two masses 220 and 215.')


def examples():
    for w,v,h,l in [('ababacdcdc','abacdc',16,12),('ababaaabbbabab','abaabbab',144,136)]:
        d=table(w)
        assert [u for u,m in d.items() if m>=h]==[v] and d[v]==h
        assert max(m for u,m in d.items() if len(u)<=(len(w)+1)//2)==l
    print('Both prior counterexamples reproduced.')


if __name__ == '__main__':
    core()
    single_block()
    examples()
