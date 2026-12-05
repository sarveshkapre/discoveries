"""Exact coefficient and seed checks for the A396846 factorial limit."""

from math import factorial


def coefficients(end):
    a = [0, 1]
    b = [1, 1]
    for n in range(2, end + 1):
        inner = sum(b[k] * a[n-k] for k in range(1, n))
        a.append((4*n*n-1) * inner)
        b.append(4*n * inner)
    return a, b


if __name__ == '__main__':
    a, b = coefficients(64)
    assert a[1:17] == [
        1, 15, 805, 75663, 10440441, 1954144335, 474557013645,
        145167574085535, 54705485777334385, 24940495354990708815,
        13546435008024043179957, 8650320332527108160364975,
        6419594395521780694929102825, 5480898554845038728214683598735,
        5335669125810777047496719125206045, 5876068749510620483756888028384950079,
    ]
    assert b[:8] == [1, 1, 8, 276, 19216, 2109180, 327968280, 68141519908]
    assert 32 * a[64] < 7 * 4**64 * factorial(64) * factorial(65)
    print('16 source terms, 8 companion terms, and x_64 < 7/4 checked')
