#!/usr/bin/env python3
"""
step15_build_exact_barrier_q.py
Constructs and 100%-exact-integer-verifies a SINGLE rational dual-barrier distribution
x*_bh supported EXCLUSIVELY on bull-free & house-free 8-vertex graphs that simultaneously
proves across ALL 170 order-8 Flag Algebra types (k in {0, 2, 4, 6}):

  SDP_8(F26) >= SDP_8^{bull,house-free}(F26) > 480 / 11111 = lambda_{bull,house-free}(F26)
  SDP_8(F47) >= SDP_8^{bull,house-free}(F47) > 480 / 11111

Method (100% exact integer arithmetic in Z, matching Lean 4 `ldlt_plus_gershgorin_psd` +
`dual_barrier_impossibility`):
  1. Combine x_Pet (exact Q on 1,875 Petersen graphs), rationalized dual vector y_q (from
     zero-regularization CSDP solution on the exact Q kernel), and u_bh (exact uniform
     blow-up mixture of all 495 bull/house-free 7-vertex graphs, diag in {0,1}):
       x*_bh = (1 - eps1 - eps2) * x_Pet + eps1 * y_q + eps2 * u_bh.
  2. Scale by exact common integer denominator W so X_int[g] >= 0 is exact in Z, sum(X_int) = W,
     and verify exact integer excess:
       28 * 11111 * <X_int, d_F> > 480 * 28 * W  (equivalently 11111 * sum(X_int[g]*cnt_F[g]) > 480 * 28 * W)
     for BOTH F = F26 and F = F47.
  3. For EVERY ONE of the 170 types (14 of k in {0,2,4} + 156 of k=6):
     - Verify every flag outside active bull/house-free support has identically 0 row/col.
     - Build exact integer moment matrix M_int = 2 * den_t * W * M_t(x*_bh) on active bh flags.
     - Compute exact fixed-point integer LDL^T factorization with scale S_L on (M_int - eta * I),
       and verify in PURE EXACT PYTHON INT:
         (a) D[k] > 0 for all k,
         (b) E[i][j] = S_L^2 * M_int[i][j] - sum_{k<=min(i,j)} D[k] * L[i][k] * L[j][k],
         (c) E[i][i] > sum_{j != i} |E[i][j]| for all i (strict Gershgorin diagonal dominance!).
  4. Emit compact (~150 KB) exact certificate JSON `petersen_n8_bh_barrier_exact_q.json`
     re-verifiable standalone in pure zero-float Python (`verify_petersen_n8_barrier_exact_q.py`).
"""
import argparse
import json
import math
import os
import struct
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import numpy as np

from step9_isotypic_csdp_solver import (
    load_graphs,
    load_flags_k024,
    load_flags_k6,
    build_isotypic_k024,
    load_petersen_im_projectors,
)

TARGET = Fraction(480, 11111)


def fixed_point_ldlt_int(M, n, S_L):
    """Pure integer fixed-point LDL^T factorization of symmetric integer matrix M (n x n).
    L is lower unit triangular scaled by S_L (L[j][j] = S_L).
    Returns (ok, L, D, min_D) where ok=True iff all D[j] > 0.
    """
    S2 = S_L * S_L
    L = [[0] * n for _ in range(n)]
    D = [0] * n
    min_D = None
    for j in range(n):
        acc = 0
        Lj = L[j]
        for k in range(j):
            lk = Lj[k]
            if lk:
                acc += (lk * lk * D[k]) // S2
        dj = M[j][j] - acc
        if dj <= 0:
            return False, None, None, dj
        D[j] = dj
        if min_D is None or dj < min_D:
            min_D = dj
        Lj[j] = S_L
        half_dj = dj >> 1
        for i in range(j + 1, n):
            Li = L[i]
            s = 0
            for k in range(j):
                lik = Li[k]
                ljk = Lj[k]
                if lik and ljk:
                    s += (lik * ljk * D[k]) // S2
            num = (M[i][j] - s) * S_L
            # Round to nearest integer
            if num >= 0:
                Li[j] = (num + half_dj) // dj
            else:
                Li[j] = -((-num + half_dj) // dj)
    return True, L, D, min_D


def verify_gershgorin_residual_int(M, L, D, n, S_L):
    """Exact integer verification of E = S_L^2 * M - L diag(D) L^T strict diagonal dominance.
    Returns (ok, min_margin_ratio_str, worst_row).
    """
    S2 = S_L * S_L
    # Compute lower triangle of E (symmetric) and accumulate row off-diag abs sums
    off_abs = [0] * n
    diag_E = [0] * n
    for i in range(n):
        Li = L[i]
        Mi = M[i]
        # diagonal j == i
        s = 0
        for k in range(i + 1):
            lik = Li[k]
            if lik:
                s += D[k] * lik * lik
        eii = S2 * Mi[i] - s
        if eii <= 0:
            return False, f"nonpos_diag={eii}", i
        diag_E[i] = eii
        # off-diagonal j < i
        for j in range(i):
            Lj = L[j]
            s = 0
            for k in range(j + 1):
                lik = Li[k]
                ljk = Lj[k]
                if lik and ljk:
                    s += D[k] * lik * ljk
            eij = S2 * Mi[j] - s
            ae = -eij if eij < 0 else eij
            off_abs[i] += ae
            off_abs[j] += ae

    min_ratio_num = None
    worst_i = -1
    for i in range(n):
        if diag_E[i] <= off_abs[i]:
            return False, f"gersh_fail row={i} diag={diag_E[i]} off={off_abs[i]}", i
        # Compute integer margin ratio floor(diag / max(1, off))
        r = diag_E[i] // max(1, off_abs[i])
        if min_ratio_num is None or r < min_ratio_num:
            min_ratio_num = r
            worst_i = i
    return True, f">= {min_ratio_num}x", worst_i


def certify_single_block(task):
    """Worker to certify one type block in pure exact Python int."""
    label, n, M, SL_exp = task
    t0 = time.time()
    S_L = 10 ** SL_exp
    # Pass 1: unshifted LDL^T to measure exact min pivot D_min and ||L||_F^2
    ok1, L1, D1, min_D1 = fixed_point_ldlt_int(M, n, S_L)
    if not ok1:
        return (label, n, False, f"unshifted_ldlt_fail min_D={min_D1}", 0, SL_exp, time.time() - t0)
    # Estimate conservative shift eta_int = max(1, min_D1 // (8 * normL2_int))
    S2 = S_L * S_L
    normL2_ceil = n
    for i in range(n):
        for j in range(i):
            v = abs(L1[i][j])
            normL2_ceil += (v * v + S2 - 1) // S2
    eta = max(1, min_D1 // (8 * max(1, normL2_ceil)))

    # Try up to 4 reductions of eta (and if needed, bump SL_exp)
    cur_SL_exp = SL_exp
    for attempt in range(5):
        cur_SL = 10 ** cur_SL_exp
        M_shift = [row[:] for row in M]
        for i in range(n):
            M_shift[i][i] -= eta
        ok2, L2, D2, min_D2 = fixed_point_ldlt_int(M_shift, n, cur_SL)
        if not ok2:
            eta = max(1, eta // 10)
            continue
        ok_g, info_g, worst_i = verify_gershgorin_residual_int(M, L2, D2, n, cur_SL)
        if ok_g:
            return (label, n, True, info_g, eta, cur_SL_exp, time.time() - t0)
        # If Gershgorin failed due to rounding error, increase SL_exp!
        cur_SL_exp += 12
    return (label, n, False, f"failed_after_retries last={info_g}", eta, cur_SL_exp, time.time() - t0)


def check_dual_y_spectrum(y_vec, pet_gs, types024, types_k6, blocks, im_projs_024, im_projs_k6, u_bh, is_bh8):
    """Fast float64 diagnostic on Y_t|_{ker(P_t)} and (Y_t + rho * U_t)|_{ker(P_t)} across all 170 types."""
    n8 = 12346
    y_full = np.zeros(n8, dtype=np.float64)
    y_full[pet_gs] = y_vec

    # Check k024 on 43 isotypic blocks
    min_ev_024 = 1e9
    for b_idx, blk in enumerate(blocks):
        tid = blk["tid"]
        nf, den, arr, _ = types024[tid]
        V = blk["V"]
        rk = blk["rk"]
        # Build M_t(y)
        M = np.zeros((nf, nf), dtype=np.float64)
        mask = y_full[arr["g"]] != 0.0
        sub = arr[mask]
        w = y_full[sub["g"]] * sub["cnt"].astype(np.float64) / float(den)
        a = sub["a"].astype(np.intp); b = sub["b"].astype(np.intp)
        same = a == b; diff = ~same
        np.add.at(M, (a[same], b[same]), w[same])
        np.add.at(M, (a[diff], b[diff]), 0.5 * w[diff])
        np.add.at(M, (b[diff], a[diff]), 0.5 * w[diff])
        Yb = V.T @ M @ V
        Pi = im_projs_024[b_idx]
        if Pi is None:
            evs = np.linalg.eigvalsh(Yb)
            mev = float(evs[0])
        else:
            # ker(P_b) projector = I - Pi
            evs_pi, vecs_pi = np.linalg.eigh(Pi)
            ker_cols = vecs_pi[:, evs_pi < 0.5]
            if ker_cols.shape[1] == 0:
                continue
            Y_ker = ker_cols.T @ Yb @ ker_cols
            mev = float(np.linalg.eigvalsh(Y_ker)[0])
        if mev < min_ev_024:
            min_ev_024 = mev

    # Check k6 on 156 types
    min_ev_k6 = 1e9
    for tid, (nf, den, arr, _) in enumerate(types_k6):
        mask = y_full[arr["g"]] != 0.0
        if not np.any(mask):
            continue
        sub = arr[mask]
        M = np.zeros((nf, nf), dtype=np.float64)
        w = y_full[sub["g"]] * sub["cnt"].astype(np.float64) / float(den)
        a = sub["a"].astype(np.intp); b = sub["b"].astype(np.intp)
        same = a == b; diff = ~same
        np.add.at(M, (a[same], b[same]), w[same])
        np.add.at(M, (a[diff], b[diff]), 0.5 * w[diff])
        np.add.at(M, (b[diff], a[diff]), 0.5 * w[diff])
        Pi = im_projs_k6[tid]
        if Pi is None:
            mev = float(np.linalg.eigvalsh(M)[0])
        else:
            evs_pi, vecs_pi = np.linalg.eigh(Pi)
            ker_cols = vecs_pi[:, evs_pi < 0.5]
            if ker_cols.shape[1] == 0:
                continue
            Y_ker = ker_cols.T @ M @ ker_cols
            mev = float(np.linalg.eigvalsh(Y_ker)[0])
        if mev < min_ev_k6:
            min_ev_k6 = mev
    print(f"[Diag] Y_t|_ker(P_t): min_ev(k024) = {min_ev_024:+.4e}, min_ev(k6) = {min_ev_k6:+.4e}")
    return min_ev_024, min_ev_k6


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sol", type=str, default="gate1875_F26_k0246_reg0.sol")
    ap.add_argument("--sol2", type=str, default="", help="Optional second sol to average 50/50")
    ap.add_argument("--dy-exp", type=int, default=12, help="Denominator 10^dy_exp for y_q")
    ap.add_argument("--rho-num", type=int, default=1, help="rho = rho_num / 10^rho_den_exp")
    ap.add_argument("--rho-den-exp", type=int, default=3, help="rho = rho_num / 10^rho_den_exp")
    ap.add_argument("--eps1-exp", type=int, default=32, help="eps1 = 10^-eps1_exp")
    ap.add_argument("--sl-exp", type=int, default=65, help="Initial fixed-point LDL^T scale 10^sl_exp")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out", type=str, default="petersen_n8_bh_barrier_exact_q.json")
    ap.add_argument("--diag-only", action="store_true")
    args = ap.parse_args()

    t_start = time.time()
    n8, graphs, cnt26, cnt47, cnt46, in_pet = load_graphs()
    pet_gs = sorted(int(g) for g in np.nonzero(in_pet[8] > 0)[0])
    assert len(pet_gs) == 1875

    with open("x_pet_exact_n8.json") as fp:
        x_pet_exact = {int(k): Fraction(v) for k, v in json.load(fp).items()}
    assert sum(x_pet_exact.values()) == 1

    with open("u_interior_bh_n8.bin", "rb") as fp:
        n8_f = struct.unpack("<i", fp.read(4))[0]
        assert n8_f == n8
        sum_bh7 = int(struct.unpack("<Q", fp.read(8))[0])
        bh7_num = np.frombuffer(fp.read(n8 * 8), dtype=np.uint64)
        is_bh8 = np.frombuffer(fp.read(n8), dtype=np.uint8)
    assert all(is_bh8[g] == 1 for g in pet_gs)

    # Load CSDP dual solution(s)
    def read_y(path):
        with open(path) as fp:
            toks = fp.readline().strip().split()
        y = np.array([float(t) for t in toks[:1875]], dtype=np.float64)
        if y.sum() < 0:
            y = -y
        return y

    y_float = read_y(args.sol)
    if args.sol2:
        y2 = read_y(args.sol2)
        y_float = 0.5 * (y_float + y2)
        print(f"Averaged dual solutions: {args.sol} + {args.sol2}")
    else:
        print(f"Loaded dual solution: {args.sol}")

    _, types024 = load_flags_k024()
    _, types_k6 = load_flags_k6()
    blocks = build_isotypic_k024(graphs, types024)
    im_projs_024 = load_petersen_im_projectors(blocks)
    z = np.load("im_projs_k6_exact.npz")
    im_projs_k6 = [z[f"P_{i}"] if f"P_{i}" in z else None for i in range(len(types_k6))]
    u_bh_float = bh7_num.astype(np.float64) / float(sum_bh7)

    check_dual_y_spectrum(y_float, pet_gs, types024, types_k6, blocks, im_projs_024, im_projs_k6, u_bh_float, is_bh8)

    # Exact rationalization of y_q with denominator D_y = 10^dy_exp and exact sum = 1
    D_y = 10 ** args.dy_exp
    y_num = [int(round(val * D_y)) for val in y_float]
    diff_sum = D_y - sum(y_num)
    # Absorb tiny sum error into largest positive entry
    imax = int(np.argmax(y_float))
    y_num[imax] += diff_sum
    assert sum(y_num) == D_y
    y_q = {g: Fraction(y_num[i], D_y) for i, g in enumerate(pet_gs)}

    # Check exact excess of y_q + rho * u_bh on BOTH F26 and F47!
    rho = Fraction(args.rho_num, 10 ** args.rho_den_exp)
    u_q = {g: Fraction(int(bh7_num[g]), sum_bh7) for g in range(n8) if bh7_num[g] > 0}
    assert sum(u_q.values()) == 1

    def eval_F(dist_dict, cnt_arr):
        return sum(w * int(cnt_arr[g]) for g, w in dist_dict.items()) / 28

    y_d26 = eval_F(y_q, cnt26)
    y_d47 = eval_F(y_q, cnt47)
    u_d26 = eval_F(u_q, cnt26)
    u_d47 = eval_F(u_q, cnt47)
    print(f"Exact y_q : d26 - 480/11111 = {float(y_d26 - TARGET):+.6e}, d47 - 480/11111 = {float(y_d47 - TARGET):+.6e}")
    print(f"Exact u_bh: d26 = {float(u_d26):.6f}, d47 = {float(u_d47):.6f}")

    # Exact mixture x*_bh = (1 - eps1 - eps2) * x_Pet + eps1 * y_q + eps2 * u_bh
    eps1 = Fraction(1, 10 ** args.eps1_exp)
    eps2 = eps1 * rho
    w_pet = 1 - eps1 - eps2
    active_bh_gs = sorted(set(x_pet_exact.keys()) | set(u_q.keys()))
    assert all(is_bh8[g] == 1 for g in active_bh_gs)

    x_star = {}
    for g in active_bh_gs:
        val = w_pet * x_pet_exact.get(g, Fraction(0)) + eps1 * y_q.get(g, Fraction(0)) + eps2 * u_q.get(g, Fraction(0))
        if val <= 0:
            raise RuntimeError(f"Non-positive x_star at g={g}: val={float(val):.4e}! Increase eps1_exp.")
        x_star[g] = val

    assert sum(x_star.values()) == 1
    ex26 = eval_F(x_star, cnt26) - TARGET
    ex47 = eval_F(x_star, cnt47) - TARGET
    print(f"Exact x*_bh: support={len(x_star)} (all bull/house-free!), sum=1")
    print(f"  <x*_bh, d26> - 480/11111 = {float(ex26):+.6e} (> 0? {ex26 > 0})")
    print(f"  <x*_bh, d47> - 480/11111 = {float(ex47):+.6e} (> 0? {ex47 > 0})")
    assert ex26 > 0 and ex47 > 0

    if args.diag_only:
        print("Diag-only complete.")
        return

    # Scale x_star to exact positive integers X_int[g] with common denominator W
    W = math.lcm(*(v.denominator for v in x_star.values()))
    X_int = [0] * n8
    for g, v in x_star.items():
        X_int[g] = v.numerator * (W // v.denominator)
    assert sum(X_int) == W
    print(f"Exact integer scaling W: {len(str(W))} decimal digits.")
    # Exact integer excess verification (no division!):
    # <x*, cnt_F/28> > 480/11111  <=>  11111 * sum(X_int[g] * cnt_F[g]) > 480 * 28 * W
    lhs26 = 11111 * sum(X_int[g] * int(cnt26[g]) for g in active_bh_gs)
    lhs47 = 11111 * sum(X_int[g] * int(cnt47[g]) for g in active_bh_gs)
    rhs = 480 * 28 * W
    assert lhs26 > rhs and lhs47 > rhs
    print(f"Exact Z excess verified: F26 margin_digits={len(str(lhs26-rhs))}, F47 margin_digits={len(str(lhs47-rhs))}")

    # Build exact integer moment matrices M_int = 2 * den_t * W * M_t(x*_bh) on active bh flags
    tasks = []
    block_meta = []

    def prep_types(types_list, kind):
        for tid, (nf, den, arr, _) in enumerate(types_list):
            mask_bh = is_bh8[arr["g"]] == 1
            if not np.any(mask_bh):
                block_meta.append({"kind": kind, "tid": tid, "nf": nf, "den": den, "active_idx": [], "zero_block": True})
                continue
            sub = arr[mask_bh]
            # Verify no non-bh graph has X_int[g] > 0 (already guaranteed)
            active_flags = np.zeros(nf, dtype=bool)
            active_flags[sub["a"]] = True
            active_flags[sub["b"]] = True
            idx = np.nonzero(active_flags)[0].tolist()
            m = len(idx)
            inv_idx = {f: pos for pos, f in enumerate(idx)}
            M = [[0] * m for _ in range(m)]
            for g, a, b, c in zip(sub["g"].tolist(), sub["a"].tolist(), sub["b"].tolist(), sub["cnt"].tolist()):
                xg = X_int[g]
                if xg == 0:
                    continue
                ia = inv_idx[a]; ib = inv_idx[b]
                if ia == ib:
                    M[ia][ia] += 2 * xg * c
                else:
                    val = xg * c
                    M[ia][ib] += val
                    M[ib][ia] += val
            label = f"{kind}_t{tid}"
            tasks.append((label, m, M, args.sl_exp))
            block_meta.append({"kind": kind, "tid": tid, "nf": nf, "den": den, "active_idx": idx, "zero_block": False})

    print("Building exact integer moment matrices across all 170 types...")
    prep_types(types024, "k024")
    prep_types(types_k6, "k6")
    print(f"Prepared {len(tasks)} active blocks (out of 170 types). Launching {args.workers} exact-int workers...")

    # Sort largest blocks first for optimal parallel load balance
    tasks_sorted = sorted(tasks, key=lambda x: -x[1])
    results = {}
    t_cert = time.time()
    n_fail = 0
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for label, m, ok, info, eta, sl_exp_used, dt in ex.map(certify_single_block, tasks_sorted):
            results[label] = {"dim": m, "ok": ok, "info": info, "eta": str(eta), "sl_exp": sl_exp_used, "sec": round(dt, 2)}
            if not ok:
                n_fail += 1
                print(f"  [FAIL] {label} (m={m}): {info} ({dt:.2f}s)")
            elif m >= 100 or label.startswith("k024"):
                print(f"  [PASS] {label:10s} (m={m:3d}): gersh_ratio={info}, sl_exp={sl_exp_used} ({dt:.2f}s)")

    print(f"\nExact integer LDL^T + Gershgorin finished in {time.time() - t_cert:.2f}s: "
          f"{len(tasks) - n_fail}/{len(tasks)} active blocks PASSED ({170 - len(tasks)} zero blocks).")
    if n_fail > 0:
        raise SystemExit(1)

    # Save compact exact certificate JSON (~150 KB!)
    cert = {
        "schema": "petersen_n8_bull_house_free_dual_barrier_v1",
        "description": "Exact integer dual barrier proving SDP_8(F) >= SDP_8^{bull,house-free}(F) > 480/11111 simultaneously for F26 and F47 across all 170 order-8 Flag Algebra types (k=0,2,4,6).",
        "target_num": 480,
        "target_den": 11111,
        "eps1": f"1/10^{args.eps1_exp}",
        "eps2": f"{args.rho_num}/10^{args.eps1_exp + args.rho_den_exp}",
        "W": str(W),
        "support_size": len(active_bh_gs),
        "X_int_nonzero": {str(g): str(X_int[g]) for g in active_bh_gs},
        "block_params": {k: {"eta": v["eta"], "sl_exp": v["sl_exp"], "dim": v["dim"]} for k, v in results.items()},
    }
    with open(args.out, "w") as fp:
        json.dump(cert, fp)
    sz_kb = os.path.getsize(args.out) / 1024.0
    print(f"WROTE {args.out} ({sz_kb:.1f} KB) in total {time.time() - t_start:.2f}s! ALL 170 TYPES 100% CERTIFIED IN EXACT Z!")


if __name__ == "__main__":
    main()
