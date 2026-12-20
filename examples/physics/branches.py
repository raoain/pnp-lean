"""复算符号表第六节的条件比较。Python 3.9+，仅需标准库。"""
from fractions import Fraction as F
from math import atanh, fsum, pi, sqrt

# OPAL 表 4b，x 从 0.10 到 0.60。Q² 以 GeV² 计，第二列为 F₂^γ/α。
DATA = [(12.1, .41), (19.9, .46), (39.7, .58), (76.4, .64), (780., .90)]


def kernel(q2, mass, steps=32768):
    """保留原低阶积分。换元 x=top-(top-0.1)u²，按整档宽度 0.5 平均。"""
    r = mass**2 / q2
    top = min(.6, 1 / (1 + 4*r))
    if top <= .1:
        return 0.

    def term(i):
        u = (i + .5) / steps
        x = top - (top - .1)*u*u
        v = sqrt(max(0., 1 - 4*r*x/(1-x)))
        val = v*(-1 + 8*x*(1-x) - 4*r*x*(1-x))
        val += 2*atanh(v)*(x*x + (1-x)**2 + 4*r*x*(1-3*x) - 8*r*r*x*x)
        return x*val*2*(top-.1)*u

    return fsum(term(i) for i in range(steps)) / (steps*pi*.5)


def branch(n, kernels):
    if n < 3 or n % 2 == 0:
        raise ValueError("候选取不小于 3 的奇数")
    u, d = F(n+1, 2*n), F(1-n, 2*n)
    a, b = (n+1)//2, (n-1)//2
    assert (a*u+b*d, a*d+b*u, n*(u*u-d*d)) == (1, 0, 1)
    light, charm = n*(u**4 + 2*d**4), n*u**4
    raw = [float(light)*l + float(charm)*c for l, c in kernels]
    pred = [DATA[0][1] + (v-raw[0]) for v in raw]
    rms = sqrt(fsum((p-y)**2 for p, (_, y) in zip(pred[1:], DATA[1:])) / (len(DATA)-1))
    return u, d, n, F(n*n-1, 2*n), pred, rms


if __name__ == "__main__":
    inputs = [(kernel(q, .325), kernel(q, 1.5)) for q, _ in DATA]
    print("Nc   u/e   d/e   CA   CF   首点定标后五档值   后四档均方根残差")
    for n in (3, 5, 7):
        u, d, ca, cf, pred, rms = branch(n, inputs)
        print(n, u, d, ca, cf, *(f"{v:.7f}" for v in pred), f"{rms:.8f}")
