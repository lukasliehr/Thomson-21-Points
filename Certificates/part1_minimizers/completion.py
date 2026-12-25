"""Step 1.9. The numerical comparisons in the proof of the completion, with rational numbers.
AnalyticArguments/part1_minimizers.md, Section 9."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Assertions required')


def main():
    h, b, a = Q('.806'), Q('.795'), Q('.44')
    s2 = (1 + a) / 2  # s^2
    assert 0 < b < h and h * h < s2 < b
    # arccos(h/s) + arccos(b/s) > arccos(h)
    assert (s2 - b * b) * (s2 - h * h) > h * h * (b - s2)**2
    # s^2 - b^2 > h^2 (1-b)^2 / (1-h^2)
    assert (s2 - b * b) * (1 - h * h) > h * h * (1 - b)**2
    # The boundary of a hole is shorter than 2 pi: cos(2 pi/5) = (sqrt(5)-1)/4 < a
    assert a > 0 and (4 * a + 1)**2 > 5
    assert b < 1 and a + b < 1 + a
    assert 2 * h * h - 1 == Q('.299272')

    def square(u):  # C(u)^2 for u >= h^2
        return h * h * (1 - u) / ((1 - h * h) * (1 + u))

    c = Q('.675')
    assert h * h < c and h * h / (1 + h * h) > square(c) > 0  # C(h^2) > C(.675)
    assert 0 < 1 - 2 * square(b) and square(c) > (1 - 2 * square(b))**2
    for u in (c, b):
        line = Q(1, 2) + Q('1.16') * (Q('.76') - u)
        assert line > 0 and line * line < square(u)
    assert Q('.255') + 3 * c == 3 * Q('.76')
    print('PASS constants of the completion')


if __name__ == '__main__':
    main()
