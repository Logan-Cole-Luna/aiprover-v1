"""Small cases of lrecF'_len_bound at the worst case: each step adds exactly |k| letters."""

import itertools


def run(cg, ck, dk, n_x, ys):
    """|f(x,y)| when |g(x)| = cg and |k(x,p)| = ck (|x|+|p|+1)^dk, bounds attained."""
    f, size = cg, []
    for i in range(ys + 1):
        size.append((i, f))
        f += ck * (n_x + i + 1) ** dk
    return size


cases = list(itertools.product(range(4), range(4), range(4), range(4)))  # cg, ck, dk, |x|
for label, extra in (("exponent D (the attempted hypothesis)", 0), ("exponent D+1", 1)):
    bad = []
    for cg, ck, dk, nx in cases:
        for i, f in run(cg, ck, dk, nx, 40):
            if f > (cg + ck) * (nx + i + 1) ** (dk + extra):
                bad.append((cg, ck, dk, nx, i, f))
                break
    print(f"{label}: {len(bad)} of {len(cases)} cases fail; first {bad[:1]} (cg, ck, dk, |x|, |y|, |f|)")
