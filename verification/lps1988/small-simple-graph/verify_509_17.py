"""Exact independent-set certificate for the simple LPS graph X^(509,17).

Run with Python 3.10 or later. All arithmetic is integral. Each quaternion is
stored up to a nonzero scalar in F_17 by making its first nonzero entry 1.
Under the usual LPS matrix map with i=4 (4²=-1 mod 17), the determinant is
a²+b²+c²+d². The classes with nonzero square determinant form PSL₂(F_17).
"""
import itertools
import math
from time import monotonic

P = 509
Q = 17
ONE = (1, 0, 0, 0)


def prime(n):
    return n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1))


def normal(coords):
    first = next(x % Q for x in coords if x % Q)
    scalar = pow(first, -1, Q)
    return tuple(scalar * x % Q for x in coords)


def norm(coords):
    return sum(x * x for x in coords)


def product(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return normal((a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                   a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e))


def inverse(x):
    a, b, c, d = x
    return normal((a, -b, -c, -d))


def group():
    square_units = {x*x % Q for x in range(1, Q)}
    vertices = []
    for pivot in range(4):
        for tail in itertools.product(range(Q), repeat=3-pivot):
            x = (0,)*pivot + (1,) + tail
            if norm(x) % Q in square_units:
                vertices.append(x)
    return vertices


def labels():
    # This is the whole integer shell: a positive odd, b,c,d even, norm P.
    shell = []
    for a in range(1, math.isqrt(P)+1, 2):
        for b in range(0, math.isqrt(P-a*a)+1, 2):
            for c in range(0, math.isqrt(P-a*a-b*b)+1, 2):
                t = P-a*a-b*b-c*c
                d = math.isqrt(t)
                if d % 2 or d*d != t:
                    continue
                signs = [{v, -v} for v in (b,c,d)]
                shell.extend((a, x, y, z) for x,y,z in itertools.product(*signs))
    assert all(norm(x) == P for x in shell)
    return shell, {normal(x) for x in shell}


def neighbor_masks(left, right, directions, same_side):
    # One bit per candidate w. Store compatible vertices for an independent
    # set containing v: exclude each neighbor and also exclude v itself.
    masks = []
    for v in left:
        vinv = inverse(v)
        masks.append(sum(1 << j for j,w in enumerate(right)
                         if (not same_side or v != w) and product(vinv,w) not in directions))
    return masks


def anchored_check(left, right, directions):
    m = len(left)
    inside = neighbor_masks(left, left, directions, True)
    across = neighbor_masks(left, right, directions, False)
    count = 0
    largest_inside = 0
    largest_across = 0

    def visit(ordered_candidates, can_add_inside, can_add_across, chosen):
        nonlocal count, largest_inside, largest_across
        if chosen == 11:
            count += 1
            largest_inside = max(largest_inside, can_add_inside.bit_count())
            largest_across = max(largest_across, can_add_across.bit_count())
            return
        # Visit all increasing choices. An ordered prefix is dropped only
        # when too few compatible vertices remain to reach eleven.
        while chosen + ordered_candidates.bit_count() >= 11:
            bit = ordered_candidates & -ordered_candidates
            j = bit.bit_length()-1
            ordered_candidates ^= bit
            visit(ordered_candidates & inside[j],
                  can_add_inside & inside[j], can_add_across & across[j], chosen+1)

    # The subgroup acts on EACH right coset by left translations. Any
    # nonempty independent subset on this side can put one element at left[0].
    assert m == len(right) and m > 11
    visit(inside[0], inside[0], across[0], 1)
    assert count > 0
    return count, largest_inside, largest_across


def main():
    start = monotonic()
    assert prime(P) and prime(Q) and P != Q and P % 4 == Q % 4 == 1
    assert pow(P, (Q-1)//2, Q) == 1
    vertices = group()
    universe = set(vertices)
    shell, directions = labels()
    n = len(vertices)
    assert n == len(universe) == Q*(Q*Q-1)//2
    # These checks establish simple degree P+1 without a sufficient-size test.
    assert len(shell) == len(set(shell)) == len(directions) == P+1
    assert ONE not in directions and directions <= universe
    assert {inverse(s) for s in directions} == directions
    triangle = next((u,v) for u in sorted(directions) for v in sorted(directions)
                    if u != v and product(inverse(u),v) in directions)
    print(f"order {n}, integer directions {len(shell)}, distinct generators {len(directions)}")
    print(f"no loops; inverse closed; triangle {ONE}, {triangle[0]}, {triangle[1]}")

    # H is the upper-triangular subgroup (the lower-left matrix entry is
    # -c+4d). We also verify order, closure and inverses directly.
    H = [x for x in vertices if (-x[2] + 4*x[3]) % Q == 0]
    Hset = set(H)
    assert 4*4 % Q == Q-1 and ONE == H[0] and ONE in Hset
    assert all(inverse(h) in Hset for h in H)
    assert all(product(h,k) in Hset for h in H for k in H)
    t = (1,13,0,1)
    assert t in universe and t not in Hset
    K = [product(h,t) for h in H]
    assert len(H) == len(set(K)) and not (Hset & set(K))
    print(f"two disjoint right cosets of size {len(H)}")

    bounds = []
    for index,(left,right) in enumerate(((H,K),(K,H)), 1):
        count, extra, other = anchored_check(left, right, directions)
        bounds.append(11+extra+other)
        print(f"side {index}: {count} independent 11-sets containing the anchor; "
              f"at most {extra} further vertices on this side and {other} across")
    # If neither side has eleven, their union contains at most twenty.
    # Otherwise the anchored exhaustive check applies to an eleven-subset.
    cap = max(2*(11-1), *bounds)
    tsize = len(H)+len(K)
    # Count pairs (g,x) with x in I and x in gT, for T=H union K:
    # each x lies in exactly |T| translates and each translate meets I in
    # at most cap vertices. Thus |I|*|T| <= cap*|G|.
    independence_upper = n*cap//tsize
    assert independence_upper**3 <= n*n
    print(f"each translate contains at most {cap} independent vertices")
    print(f"alpha <= floor({n}*{cap}/{tsize}) = {independence_upper}")
    print(f"{independence_upper}^3 = {independence_upper**3} <= {n}^2 = {n*n}")
    print(f"seconds {monotonic()-start:.2f}")


if __name__ == "__main__":
    main()
