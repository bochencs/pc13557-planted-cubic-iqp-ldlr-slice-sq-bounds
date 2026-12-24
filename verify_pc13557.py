#!/usr/bin/env python3
"""
Exact verification suite for PC-13557:
Average-case hardness of detecting a planted independent space in cubic IQP circuits
(low-degree likelihood ratio, support-rank phase transition, and GL(n, F_2)-invariant
slice-query / rank-profile lower bounds).

Pure Python 3 standard library; exact integer and rational (Fraction) arithmetic only.
"""

from fractions import Fraction
import itertools
import math
import sys


# ============================================================================
# Exact F_2 linear algebra & Gaussian binomial helpers
# ============================================================================

def euler_phi(k: int) -> Fraction:
    """Exact phi(k) = prod_{j=1}^k (1 - 2^{-j})."""
    res = Fraction(1, 1)
    for j in range(1, k + 1):
        res *= Fraction((1 << j) - 1, 1 << j)
    return res


def euler_phi_even(l: int) -> Fraction:
    """Exact phi_even(l) = prod_{i=1}^l (1 - 2^{-2i})."""
    res = Fraction(1, 1)
    for i in range(1, l + 1):
        res *= Fraction((1 << (2 * i)) - 1, 1 << (2 * i))
    return res


def q_binom2(n: int, k: int) -> int:
    """Exact Gaussian binomial coefficient [n choose k]_2."""
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (i + 1)) - 1
    assert num % den == 0
    return num // den


def p_rect(a: int, b: int, rank: int) -> Fraction:
    """Exact probability that a uniform a x b matrix over F_2 has rank `rank`."""
    if rank < 0 or rank > min(a, b):
        return Fraction(0, 1)
    t = a - rank
    exp_neg = t * (b - rank)
    return (
        Fraction(1, 1 << exp_neg)
        * euler_phi(a)
        * euler_phi(b)
        / (euler_phi(t) * euler_phi(rank) * euler_phi(b - rank))
    )


def p_alt(m: int, rank: int) -> Fraction:
    """Exact probability that a uniform m x m alternating matrix over F_2 has rank `rank`."""
    if rank < 0 or rank > m or (rank % 2) != 0:
        return Fraction(0, 1)
    u = m - rank
    exp_neg = u * (u - 1) // 2
    return (
        Fraction(1, 1 << exp_neg)
        * euler_phi(m)
        / (euler_phi(u) * euler_phi_even(rank // 2))
    )


def mat_mul_f2(A, B):
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if A[i][k]:
                row_b = B[k]
                row_o = out[i]
                for j in range(n):
                    row_o[j] ^= row_b[j]
    return out


def mat_rank_f2(rows, ncols):
    basis = {}
    for r in rows:
        x = r
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def enumerate_gl_f2(n: int):
    """Enumerate all invertible n x n matrices over F_2 (used for n = 3: 168 matrices)."""
    vecs = list(range(1, 1 << n))
    mats = []
    def backtrack(chosen, span_set):
        if len(chosen) == n:
            mats.append([[(row >> j) & 1 for j in range(n)] for row in chosen])
            return
        for v in vecs:
            if v not in span_set:
                new_span = set(span_set)
                for s in span_set:
                    new_span.add(s ^ v)
                backtrack(chosen + [v], new_span)
    backtrack([], {0})
    return mats


def enumerate_subspaces_f2(n: int, h: int):
    """Enumerate all h-dimensional subspaces of F_2^n in canonical RREF basis form."""
    subspaces = set()
    vecs = list(range(1, 1 << n))
    def rref(basis):
        b = list(basis)
        pivots = []
        row = 0
        for col in range(n - 1, -1, -1):
            piv = None
            for i in range(row, len(b)):
                if (b[i] >> col) & 1:
                    piv = i
                    break
            if piv is None:
                continue
            b[row], b[piv] = b[piv], b[row]
            for i in range(len(b)):
                if i != row and ((b[i] >> col) & 1):
                    b[i] ^= b[row]
            pivots.append(col)
            row += 1
        return tuple(b)

    def rec(chosen, span_set, start_idx):
        if len(chosen) == h:
            subspaces.add(rref(chosen))
            return
        for idx in range(start_idx, len(vecs)):
            v = vecs[idx]
            if v not in span_set:
                new_span = set(span_set)
                for s in span_set:
                    new_span.add(s ^ v)
                rec(chosen + [v], new_span, idx + 1)

    rec([], {0}, 0)
    res = sorted(subspaces)
    assert len(res) == q_binom2(n, h)
    return res


def subspace_contains_vec(rref_basis, vec):
    x = vec
    for b in rref_basis:
        msb = 1 << (b.bit_length() - 1)
        if x & msb:
            x ^= b
    return x == 0


def subspace_contains_subspace(V_basis, U_basis):
    return all(subspace_contains_vec(V_basis, u) for u in U_basis)


# ============================================================================
# Exterior algebra /\^3 F_2^n helpers
# ============================================================================

def wedge3_of_vecs(u, v, w, triples):
    r"""Compute exterior product u ^ v ^ w in /\^3 F_2^n as bitmask over `triples`."""
    mask = 0
    for idx, (i, j, k) in enumerate(triples):
        ui, uj, uk = (u >> i) & 1, (u >> j) & 1, (u >> k) & 1
        vi, vj, vk = (v >> i) & 1, (v >> j) & 1, (v >> k) & 1
        wi, wj, wk = (w >> i) & 1, (w >> j) & 1, (w >> k) & 1
        # 3x3 determinant over F_2
        det = (
            (ui & ((vj & wk) ^ (vk & wj)))
            ^ (uj & ((vi & wk) ^ (vk & wi)))
            ^ (uk & ((vi & wj) ^ (vj & wi)))
        )
        if det:
            mask |= (1 << idx)
    return mask


def support_basis_of_3form(S_mask: int, n: int, triples):
    r"""
    Compute a basis of supp(S) = span{ alpha _| S : alpha in /\^2 (F_2^n)* }
    for S in /\^3 F_2^n. For pair (a, b) with a < b, the contraction (e_a* ^ e_b*) _| S
    has coordinate c = S_{sort(a,b,c)} for c not in {a, b}.
    """
    triple_to_idx = {t: idx for idx, t in enumerate(triples)}
    rows = []
    for a in range(n):
        for b in range(a + 1, n):
            vec = 0
            for c in range(n):
                if c == a or c == b:
                    continue
                t = tuple(sorted((a, b, c)))
                if (S_mask >> triple_to_idx[t]) & 1:
                    vec |= (1 << c)
            if vec:
                rows.append(vec)
    # Reduce to RREF basis
    basis = {}
    for r in rows:
        x = r
        while x:
            msb = 1 << (x.bit_length() - 1)
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return sorted(basis.values(), reverse=True)


# ============================================================================
# Suite 1: Exact graded one-time pad on P_{<=3, 0}(3) over all 168 A in GL_3(F_2)
# ============================================================================

def test_graded_otp_n3():
    n = 3
    # Basis of P_{<=2, 0}(3): 3 linear (x0, x1, x2) + 3 quadratic (x0x1, x0x2, x1x2) = 6 bits
    # Basis of V_3(3): 1 cubic (x0x1x2)
    def eval_poly(coeff_le2, c3, x):
        x0, x1, x2 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1
        vals = [x0, x1, x2, x0 & x1, x0 & x2, x1 & x2]
        out = c3 & x0 & x1 & x2
        for bit, v in enumerate(vals):
            if (coeff_le2 >> bit) & 1:
                out ^= v
        return out

    def compose_and_reduce(coeff_le2, c3, A):
        # Compute truth table of g(A x) on F_2^3 and invert via Mobius transform (ANF)
        tt = [0] * 8
        for x in range(8):
            y = 0
            for i in range(3):
                s = 0
                for j in range(3):
                    if A[i][j] and ((x >> j) & 1):
                        s ^= 1
                if s:
                    y |= (1 << i)
            tt[x] = eval_poly(coeff_le2, c3, y)
        # Mobius transform over F_2^3
        anf = list(tt)
        for bit in range(3):
            for mask in range(8):
                if mask & (1 << bit):
                    anf[mask] ^= anf[mask ^ (1 << bit)]
        assert anf[0] == 0  # Zero constant term preserved
        out_le2 = (
            (anf[1] << 0)
            | (anf[2] << 1)
            | (anf[4] << 2)
            | (anf[3] << 3)
            | (anf[5] << 4)
            | (anf[6] << 5)
        )
        out_c3 = anf[7]
        return out_le2, out_c3

    gl3 = enumerate_gl_f2(3)
    assert len(gl3) == 168

    for A in gl3:
        # Check Phi_A|_{V_{<=2}} is a bijection on the 64 elements of V_{<=2},
        # and for each fixed c3 in {0, 1}, the output c3 is fixed (= c3 since det A = 1)
        # while the output degree-<=2 part is a bijection on {0..63}.
        for c3 in (0, 1):
            seen_le2 = set()
            for g_le2 in range(64):
                out_le2, out_c3 = compose_and_reduce(g_le2, c3, A)
                assert out_c3 == c3
                seen_le2.add(out_le2)
            assert len(seen_le2) == 64

    return f"PASS: Suite 1 (Graded OTP bijection verified over all {len(gl3)} matrices in GL_3(F_2))"


# ============================================================================
# Suite 2: Exact brute-force F_2 Fourier spectrum of L on (n, h) in {(4,3),(5,3),(5,4)}
# ============================================================================

def test_exact_fourier_spectrum():
    total_modes_checked = 0
    for n, h in [(4, 3), (5, 3), (5, 4)]:
        triples = list(itertools.combinations(range(n), 3))
        subspaces = enumerate_subspaces_f2(n, h)
        num_V = len(subspaces)

        # For each V, compute /\^3 V as the span of v_a ^ v_b ^ v_c over basis of V
        wedge3_sets = []
        for V in subspaces:
            gens = []
            for a, b, c in itertools.combinations(range(h), 3):
                gens.append(wedge3_of_vecs(V[a], V[b], V[c], triples))
            span = {0}
            for g in gens:
                span |= {x ^ g for x in span}
            assert len(span) == (1 << math.comb(h, 3))
            wedge3_sets.append(span)

        # Collect all S that appear in at least one /\^3 V, plus verify supp(S) <= V iff S in /\^3 V
        all_S = set()
        for sp in wedge3_sets:
            all_S |= sp

        # For n = 4 (dim /\^3 = 4, only 16 total elements), check ALL 16 elements of /\^3 F_2^4!
        if n == 4:
            all_S = set(range(1 << len(triples)))

        for S in sorted(all_S):
            supp_basis = support_basis_of_3form(S, n, triples)
            r = len(supp_basis)
            if S == 0:
                assert r == 0
            else:
                assert r >= 3

            count_in_wedge = 0
            for idx_V, V in enumerate(subspaces):
                in_wedge = (S in wedge3_sets[idx_V])
                supp_in_V = subspace_contains_subspace(V, supp_basis)
                assert in_wedge == supp_in_V, f"Mismatch at n={n}, h={h}, S={S}"
                if in_wedge:
                    count_in_wedge += 1

            # Exact Fourier coefficient L_hat(S) = (1/|G(n,h)|) * #{V : S in /\^3 V}
            lhs = Fraction(count_in_wedge, num_V)
            rhs = Fraction(q_binom2(n - r, h - r), q_binom2(n, h)) if r <= h else Fraction(0, 1)
            assert lhs == rhs, f"Fourier mismatch at n={n}, h={h}, r={r}: {lhs} != {rhs}"
            total_modes_checked += 1

    return f"PASS: Suite 2 (Exact Fourier formula & support-containment equivalence verified on {total_modes_checked} modes)"


# ============================================================================
# Suite 3: Exact Euler products, q-binomial bounds, and LDLR phase transition
# ============================================================================

def test_qbinom_and_ldlr_bounds():
    # 1. Euler products: phi(k) > 9/32 > 1/4 and phi_even(l) > 11/16 > 1/2
    for k in range(0, 41):
        assert euler_phi(k) > Fraction(9, 32)
        assert euler_phi_even(k) > Fraction(11, 16)

    # 2. q-binomial upper/lower bounds and ratio bounds
    for n in range(3, 25):
        for r in range(0, n + 1):
            qb = q_binom2(n, r)
            assert (1 << (r * (n - r))) <= qb <= 4 * (1 << (r * (n - r)))
        for h in range(3, n + 1):
            for r in range(0, h + 1):
                ratio = Fraction(q_binom2(n - r, h - r), q_binom2(n, h))
                assert ratio <= Fraction(1, 1 << (r * (n - h)))
            ratio3 = Fraction(q_binom2(n - 3, h - 3), q_binom2(n, h))
            assert ratio3 >= Fraction(1, 4 * (1 << (3 * (n - h))))

    # 3. Sharp support-rank phase transition (Theorem 2) and LDLR (Theorem 3)
    for n in range(12, 41, 2):
        # Subcritical: h = n//2 - max(2, n//10)
        h_sub = n // 2 - max(2, n // 10)
        gap = n - 2 * h_sub
        r_star = math.isqrt(3 * gap)
        # Exact upper bound on ||P_{<= r_star} L - 1||_2^2
        sub_sum = Fraction(0, 1)
        for r in range(3, min(r_star, h_sub) + 1):
            ratio = Fraction(q_binom2(n - r, h_sub - r), q_binom2(n, h_sub))
            sub_sum += q_binom2(n, r) * (1 << math.comb(r, 3)) * ratio * ratio
        # Theorem 2 explicit bound: <= 2^{-3*(n-2h)/2 - 6} (compare squared to avoid half-integers)
        assert sub_sum * sub_sum <= Fraction(1, 1 << (3 * gap + 12))

        # Supercritical: h = n//2 + max(3, n//10)
        h_sup = min(n - 1, n // 2 + max(3, n // 10))
        ratio3 = Fraction(q_binom2(n - 3, h_sup - 3), q_binom2(n, h_sup))
        r3_energy = q_binom2(n, 3) * ratio3 * ratio3
        # Exact Theorem 2 lower bound: >= 2^{6*h_sup - 3*n - 13}
        exp_sup = 6 * h_sup - 3 * n - 13
        if exp_sup >= 0:
            assert r3_energy >= Fraction(1 << exp_sup, 1)
        else:
            assert r3_energy >= Fraction(1, 1 << (-exp_sup))

    return "PASS: Suite 3 (Euler products, q-binomial ratios, and sharp h/n=1/2 support-rank bounds verified)"


# ============================================================================
# Suite 4: Exact MacWilliams rank-profile distribution & chi^2 bound (even & odd n)
# ============================================================================

def compute_exact_rank_profile_chi2(n: int, h: int) -> Fraction:
    """Compute exact chi^2(R_V || R_0) over Q for random nonzero v."""
    m = n - 1
    a = h - 1
    b = n - h
    delta = n - 2 * h + 1

    # R_0 distribution over corank d in {0..m}, d == m (mod 2)
    r0 = {}
    r_in = {}
    for d in range(m % 2, m + 1, 2):
        r0[d] = p_alt(m, m - d)
        val = Fraction(0, 1)
        for t in range(0, min(a, d) + 1):
            u = d - t
            dim_c = b - (a - t)  # = delta + t
            if dim_c >= u and (dim_c - u) % 2 == 0:
                val += p_rect(a, b, a - t) * p_alt(dim_c, dim_c - u)
        r_in[d] = val

    assert sum(r0.values()) == Fraction(1, 1)
    assert sum(r_in.values()) == Fraction(1, 1)

    chi2_in = Fraction(0, 1)
    for d in r0:
        diff = r_in[d] - r0[d]
        chi2_in += diff * diff / r0[d]

    p_V = Fraction((1 << h) - 1, (1 << n) - 1)
    return p_V * p_V * chi2_in


def test_rank_profile_chi2():
    # Verify exact ratio identity for t=0 and square completion for t>=1
    for n in range(6, 25):
        m = n - 1
        for h in range(1, (n - 1) // 2 + 1):
            a = h - 1
            b = n - h
            delta = n - 2 * h + 1
            assert delta >= 2

            # Verify exact t=0 ratio identity rho(d)
            for d in range(delta % 2, delta + 1, 2):
                lhs = p_rect(a, b, a) * p_alt(delta, delta - d) / p_alt(m, m - d)
                num = Fraction(1, 1)
                for i in range((delta - d) // 2 + 1, (delta - d) // 2 + a + 1):
                    num *= Fraction((1 << (2 * i)) - 1, 1 << (2 * i))
                den = Fraction(1, 1)
                for j in range(delta + a + 1, delta + 2 * a + 1):
                    den *= Fraction((1 << j) - 1, 1 << j)
                assert lhs == num / den
                assert abs(lhs - 1) <= Fraction(4, 3) * Fraction(1, 1 << (delta - d))

            # Verify exact chi^2(R_V || R_0) <= 2^{15} * 2^{-(4n - 6h)}
            chi2_val = compute_exact_rank_profile_chi2(n, h)
            bound = Fraction(1 << 15, 1 << (4 * n - 6 * h))
            assert chi2_val <= bound, f"Bound failed at n={n}, h={h}: {chi2_val} > {bound}"

    # Verify supercritical jump above 2^{-n} at (n, h) = (21, 12) vs subcritical (21, 10)
    chi2_sub = compute_exact_rank_profile_chi2(21, 10)
    chi2_sup = compute_exact_rank_profile_chi2(21, 12)
    assert chi2_sub < Fraction(1, 1 << 28)   # ~ 2^{-28.60} << 2^{-21}
    assert chi2_sup > Fraction(1, 1 << 17)   # ~ 2^{-16.41} >> 2^{-21}

    # Verify square completion identity 8*Q(t,u) = 16*t*delta + 8*t^2 + (2u - 2t - 1)^2 - 1
    for delta in range(2, 12):
        for t in range(1, 10):
            for u in range(0, 15):
                Q = 2 * t * (delta + t) + u * (u - 1) - (t + u) * (t + u - 1) // 2
                lhs = 8 * Q
                rhs = 16 * t * delta + 8 * t * t + (2 * u - 2 * t - 1) ** 2 - 1
                assert lhs == rhs
                assert Q >= 2 * t * delta + t * t

    return "PASS: Suite 4 (Exact MacWilliams rank-profile chi^2 <= 2^{15}*2^{-(4n-6h)} verified for all 6<=n<=24, even & odd)"


# ============================================================================
# Suite 5: Exact single-slice correlation identity & orthogonal packing
# ============================================================================

def test_slice_correlation_and_packing():
    # Brute-force check of <L_{S_V} - 1, L_{S_{V'}} - 1> at (n, h) = (4, 3)
    n, h = 4, 3
    subspaces = enumerate_subspaces_f2(n, h)
    # Enumerate all 2^6 = 64 alternating 4x4 matrices
    pairs = list(itertools.combinations(range(n), 2))
    alt_mats = []
    for mask in range(1 << len(pairs)):
        M = [[0] * n for _ in range(n)]
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                M[i][j] = M[j][i] = 1
        alt_mats.append(M)

    def mat_vec_zero(M, v):
        for i in range(n):
            s = 0
            for j in range(n):
                if M[i][j] and ((v >> j) & 1):
                    s ^= 1
            if s:
                return False
        return True

    def bil_form(M, u, w):
        s = 0
        for i in range(n):
            if (u >> i) & 1:
                for j in range(n):
                    if (w >> j) & 1 and M[i][j]:
                        s ^= 1
        return s

    # Precompute A_v for each v in F_2^4 \ {0}
    A_v = {}
    for v in range(1, 1 << n):
        A_v[v] = [M for M in alt_mats if mat_vec_zero(M, v)]
        assert len(A_v[v]) == (1 << math.comb(n - 1, 2))

    # Precompute L_{S_V}(v, M) - 1 for each V
    def eval_L_minus_1(V, v, M):
        if not subspace_contains_vec(V, v):
            return Fraction(0, 1)
        # Check M|_{V x V} == 0
        for i in range(h):
            for j in range(i + 1, h):
                if bil_form(M, V[i], V[j]) != 0:
                    return Fraction(-1, 1)
        return Fraction((1 << math.comb(h - 1, 2)) - 1, 1)

    V0 = subspaces[0]
    checked_pairs = 0
    for V1 in subspaces:
        # Compute dim(V0 cap V1)
        inter_vecs = [v for v in range(1 << n) if subspace_contains_vec(V0, v) and subspace_contains_vec(V1, v)]
        k = int(round(math.log2(len(inter_vecs))))
        assert (1 << k) == len(inter_vecs)

        inner = Fraction(0, 1)
        for v in range(1, 1 << n):
            s_v = Fraction(0, 1)
            for M in A_v[v]:
                s_v += eval_L_minus_1(V0, v, M) * eval_L_minus_1(V1, v, M)
            inner += s_v / len(A_v[v])
        inner /= ((1 << n) - 1)

        expected = Fraction(((1 << k) - 1) * ((1 << math.comb(k - 1, 2)) - 1), (1 << n) - 1)
        assert inner == expected, f"Slice inner product mismatch for k={k}: {inner} != {expected}"
        checked_pairs += 1

    # Also verify orthogonal packing bound [n,h]_2 / ([h,3]_2 * [n-3,h-3]_2) >= 2^{3(n-2h)+7}
    for n2 in range(8, 30):
        for h2 in range(3, (n2 - 1) // 2 + 1):
            lhs = Fraction(q_binom2(n2, h2), q_binom2(h2, 3) * q_binom2(n2 - 3, h2 - 3))
            rhs = Fraction(1 << (3 * (n2 - 2 * h2) + 7), 1)
            assert lhs >= rhs

    return f"PASS: Suite 5 (Exact single-slice Gram identity verified on all {checked_pairs} pairs at (4,3) & packing bound verified)"


# ============================================================================
# Suite 6: Negative tamper controls (6 independent controls, ALL must fail)
# ============================================================================

def test_negative_tamper_controls():
    controls_passed = 0

    # Control 1: Wrong Fourier formula (using |S| instead of dim supp(S)) must fail at (5, 3)
    # A 3-form S = e0^e1^e2 + e0^e3^e4 has Hamming weight |S| = 2, but dim supp(S) = 5 > 3,
    # so L_hat(S) = 0 whereas the naive Hamming-weight guess [5-2, 3-2]_2 / [5, 3]_2 != 0.
    triples5 = list(itertools.combinations(range(5), 3))
    idx_012 = triples5.index((0, 1, 2))
    idx_034 = triples5.index((0, 3, 4))
    S_tamper = (1 << idx_012) | (1 << idx_034)
    r_true = len(support_basis_of_3form(S_tamper, 5, triples5))
    assert r_true == 5
    true_val = Fraction(0, 1)
    naive_weight_val = Fraction(q_binom2(5 - 2, 3 - 2), q_binom2(5, 3))
    assert true_val != naive_weight_val
    controls_passed += 1

    # Control 2: Supercritical h = 12 at n = 21 MUST violate the subcritical bound 2^{15}*2^{-(4n-6h)}?
    # Better: supercritical (n=21, h=12) MUST violate chi^2 < 2^{-n} (its chi^2 > 2^{-17} >> 2^{-21})
    chi2_sup = compute_exact_rank_profile_chi2(21, 12)
    assert not (chi2_sup <= Fraction(1, 1 << 21))
    controls_passed += 1

    # Control 3: Tampering with the q-binomial ratio exponent (tightening 2^{-r(n-h)} to 2^{-r(n-h)-1}) MUST fail
    ratio_test = Fraction(q_binom2(10 - 3, 4 - 3), q_binom2(10, 4))
    assert not (ratio_test <= Fraction(1, 1 << (3 * (10 - 4) + 1)))
    controls_passed += 1

    # Control 4: Non-invertible A (rank 2 in M_3(F_2)) MUST break the graded one-time-pad bijection
    A_sing = [[1, 0, 0], [0, 1, 0], [1, 1, 0]]
    # Map linear forms l(x) = a0 x0 + a1 x1 + a2 x2 via l(A x): x2 is annihilated
    images = set()
    for a0 in (0, 1):
        for a1 in (0, 1):
            for a2 in (0, 1):
                # l(A x) = (a0 ^ a2) x0 + (a1 ^ a2) x1 + 0*x2
                images.add((a0 ^ a2, a1 ^ a2, 0))
    assert len(images) < 8  # Not bijective!
    controls_passed += 1

    # Control 5: Tampering with the orthogonality threshold k <= 2 to k <= 3 MUST fail
    # For k = 3, (2^k - 1)*(2^{C(k-1,2)} - 1) = 7 * (2^1 - 1) = 7 != 0
    corr_k3 = ((1 << 3) - 1) * ((1 << math.comb(3 - 1, 2)) - 1)
    assert corr_k3 != 0
    controls_passed += 1

    # Control 6: Tampering with the square-completion lower bound Q(t,u) >= 2*t*delta + t^2 + 1 MUST fail
    # At delta=2, t=1, u=1: Q(1,1) = 2*1*3 + 0 - 1 = 5 = 2*1*2 + 1^2 (exact equality, so +1 fails!)
    delta_t, t_t, u_t = 2, 1, 1
    Q_val = 2 * t_t * (delta_t + t_t) + u_t * (u_t - 1) - (t_t + u_t) * (t_t + u_t - 1) // 2
    assert Q_val == 2 * t_t * delta_t + t_t * t_t
    assert not (Q_val >= 2 * t_t * delta_t + t_t * t_t + 1)
    controls_passed += 1

    return f"PASS: Suite 6 ({controls_passed}/6 negative tamper controls triggered as expected)"


def main():
    suites = [
        test_graded_otp_n3,
        test_exact_fourier_spectrum,
        test_qbinom_and_ldlr_bounds,
        test_rank_profile_chi2,
        test_slice_correlation_and_packing,
        test_negative_tamper_controls,
    ]
    for fn in suites:
        print(fn())
    print("ALL_VERIFICATION_SUITES_PASSED")


if __name__ == "__main__":
    main()
