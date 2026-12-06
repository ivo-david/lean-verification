"""Find `linear_combination` certificates for Lean.

Given a target polynomial identity E = 0 and hypotheses g_i = 0, the division algorithm
writes E = sum q_i * g_i. Then `linear_combination q_1 * h_1 + ... + q_k * h_k` proves
the goal in Lean, where h_i : lhs_i = rhs_i and g_i = lhs_i - rhs_i.

This tool only *finds* certificates. Lean re-checks every one, so it is not part of
the trusted base.

Usage (as a module):
    from lc import cert
    cert(goal_lhs - goal_rhs, [(name, lhs - rhs), ...], gens)
prints the Lean `linear_combination` argument, or reports a nonzero remainder.
"""
import sympy as sp


def cert(E, hyps, gens, order="lex"):
    names = [h[0] for h in hyps]
    polys = [sp.expand(h[1]) for h in hyps]
    q, r = sp.reduced(sp.expand(E), polys, *gens, order=order)
    if r != 0:
        print("REMAINDER (not in ideal by plain division):", r)
        return None
    terms = []
    for n, qi in zip(names, q):
        qi = sp.factor(qi)
        if qi != 0:
            terms.append(f"({sp.sstr(qi)}) * {n}")
    s = " + ".join(terms) if terms else "0"
    s = s.replace("**", "^")
    print("linear_combination", s)
    return s
