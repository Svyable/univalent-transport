"""Finite controls for UnivalentTransport.lean.

Models equivalences as permutations of a finite set and checks the same
claims the Lean file proves: predicate/op/count transport, round-trip,
composition, identity boundary, dependence on the chosen equivalence,
and the constant-map falsifier.  Explicit guards only (no bare assert),
so this passes identically under `python3 -O`.
"""


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL {msg}")


# An equiv on {0..n-1} as (toFun list, invFun list).
def mk_equiv(perm):
    inv = [None] * len(perm)
    for a, b in enumerate(perm):
        inv[b] = a
    check(all(v is not None for v in inv), "perm is bijective")
    return (list(perm), inv)


def refl(n):
    return mk_equiv(list(range(n)))


def symm(e):
    return (e[1], e[0])


def trans(e, f):
    return mk_equiv([f[0][e[0][a]] for a in range(len(e[0]))])


def transport_pred(e, pred):
    # pred: set of domain elements; result: set of codomain elements
    return {b for b in range(len(e[0])) if e[1][b] in pred}


def transport_op(e, op):
    n = len(e[0])
    return [[e[0][op[e[1][x]][e[1][y]]] for y in range(n)] for x in range(n)]


def count_sat(e, test, xs):
    return sum(1 for b in (e[0][a] for a in xs) if test[e[1][b]])


# Positive: a nontrivial permutation transports predicate/op/count.
e = mk_equiv([1, 2, 0])          # 3-cycle
f = mk_equiv([2, 1, 0])          # reversal
pred = {0, 2}
check(transport_pred(e, pred) == {0, 1}, "positive predicate transport")
add_mod3 = [[(a + b) % 3 for b in range(3)] for a in range(3)]
top = transport_op(e, add_mod3)
for x in range(3):
    for y in range(3):
        for z in range(3):
            check(top[top[x][y]][z] == top[x][top[y][z]],
                  "transported op stays associative")
check(count_sat(e, [True, False, True], [0, 1, 2, 2]) == 3,
      "positive count transport")
check(len([e[0][a] for a in [0, 1, 2, 2]]) == 4, "length preserved")

# Round-trip and composition.
check(transport_pred(symm(e), transport_pred(e, pred)) == pred,
      "predicate round-trip")
check(transport_op(symm(e), transport_op(e, add_mod3)) == add_mod3,
      "op round-trip")
check(transport_pred(trans(e, f), pred)
      == transport_pred(f, transport_pred(e, pred)),
      "composition of transports")

# Boundary: identity equiv transport is the identity; empty list fixed.
check(transport_pred(refl(3), pred) == pred, "boundary identity predicate")
check(transport_op(refl(3), add_mod3) == add_mod3, "boundary identity op")
check(count_sat(e, [True, True, True], []) == 0, "boundary empty count")

# Transport is data: refl vs swap on Bool move {True} differently.
swap = mk_equiv([1, 0])
check(transport_pred(refl(2), {1}) != transport_pred(swap, {1}),
      "transport depends on the equiv")
check(transport_pred(swap, {1}) == {0}, "swap moves true to false")

# Falsifier: constant map Bool->Bool has no left inverse (exhaustive),
# its round trip fails, and naive transport along it loses {False}.
const = [1, 1]
for g0 in range(2):
    for g1 in range(2):
        g = [g0, g1]
        check(not all(g[const[a]] == a for a in range(2)),
              "const map has no left inverse")
check(not all(const[const[a]] == a for a in range(2)),
      "const round-trip fails")
naive = {b for b in range(2) if const[b] == 0}   # transport of {False}
check(naive == set(), "naive const transport loses the predicate")

print("PASS univalent-transport controls")
