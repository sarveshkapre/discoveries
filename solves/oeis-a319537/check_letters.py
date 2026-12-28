"""Recover the finite prefix, then compare a FIFO implementation to OEIS."""

from collections import Counter, deque
from hashlib import sha256
from itertools import count

SMALL = ("_ one two three four five six seven eight nine ten eleven twelve "
         "thirteen fourteen fifteen sixteen seventeen eighteen nineteen").split()
TENS = "_ _ twenty thirty forty fifty sixty seventy eighty ninety".split()
DIGEST = "4ac20545370c10d9c699e294e40a7ec4174a677ecb7563afc02484215172e51e"


def name(n):
    """Only arguments below a million occur in this check."""
    assert 0 <= n < 1_000_000
    if n == 0:
        return ""
    for unit, label in ((1000, "thousand"), (100, "hundred")):
        if n >= unit:
            q, r = divmod(n, unit)
            return name(q) + label + name(r)
    if n < 20:
        return SMALL[n]
    q, r = divmod(n, 10)
    return TENS[q] + name(r)


def start():
    chosen = []
    text = ""
    for _ in range(28):
        for n in count(1):
            if n in chosen:
                continue
            attempt = text + name(n)
            if all(i > len(attempt) or attempt[i - 1] == "e" for i in chosen + [n]):
                chosen.append(n)
                text = attempt
                break
    available = [i for i, c in enumerate(text, 1) if c == "e"]
    assert all(i in available for i in chosen)
    pending = deque(i for i in available if i not in chosen)
    assert (len(text), len(pending), chosen[-1], pending[0]) == (311, 36, 301, 146)
    return chosen, len(text), pending


def main():
    histogram = Counter(name(i).count("e") for i in range(1000))
    assert (histogram[0], histogram[1]) == (20, 93)
    assert max(len(name(i)) for i in range(1000)) == 24
    chosen, stop, pending = start()
    while len(chosen) < 10_000:
        x = pending.popleft()
        assert len(chosen) == 28 or x > chosen[-1]
        chosen.append(x)
        word = name(x)
        pending.extend(i for i, c in enumerate(word, stop + 1) if c == "e")
        stop += len(word)
        if len(chosen) == 200:
            assert (x, stop, len(pending)) == (1121, 3740, 429)
    data = "".join(f"{i} {x}\n" for i, x in enumerate(chosen, 1)).encode("ascii")
    assert sha256(data).hexdigest() == DIGEST
    print("Matched the 10,000-term b-file. Final term", chosen[-1])


if __name__ == "__main__":
    main()
