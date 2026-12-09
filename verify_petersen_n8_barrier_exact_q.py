#!/usr/bin/env python3
"""
verify_petersen_n8_barrier_exact_q.py
100% standalone, pure-integer, ZERO-FLOAT (AST 0/0/0) independent verifier for the
bull-free & house-free order-8 Flag Algebra dual barrier theorem:

  SDP_8(F26) >= SDP_8^{bull,house-free}(F26) > 480 / 11111 = lambda_{bull,house-free}(F26)
  SDP_8(F47) >= SDP_8^{bull,house-free}(F47) > 480 / 11111

Zero external dependencies (Python 3 stdlib only: json, os, struct, sys, time, concurrent.futures).
Zero floats anywhere (no float literals, no float() calls, no floating-point division `/`).
Every check corresponds 1-to-1 to the formal hypotheses of `ldlt_plus_gershgorin_psd` and
`dual_barrier_impossibility` in `PetersenInducibility.lean`.
"""
import json
import os
import struct
import sys
import time
from concurrent.futures import ProcessPoolExecutor


def decode_colex_8(code):
    """Decode colexicographic 28-bit integer code of an 8-vertex graph to adjacency bitmasks."""
    adj = [0] * 8
    bit = 27
    for j in range(1, 8):
        for i in range(j):
            if (code >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            bit -= 1
    return adj


def has_bull_or_house_8(adj):
    """Exact combinatorial check whether 8-vertex graph contains an induced bull or house."""
    for a in range(8):
        for b in range(a + 1, 8):
            for c in range(b + 1, 8):
                for d in range(c + 1, 8):
                    for e in range(d + 1, 8):
                        vs = (a, b, c, d, e)
                        mask = (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
                        odeg = [(adj[v] & mask).bit_count() for v in vs]
                        sdeg = sorted(odeg)
                        ssum = sum(sdeg)
                        if ssum == 10 and sdeg == [1, 1, 2, 3, 3]:
                            return True
                        if ssum == 12 and sdeg == [2, 2, 2, 3, 3]:
                            d3 = [vs[k] for k in range(5) if odeg[k] == 3]
                            if (adj[d3[0]] >> d3[1]) & 1:
                                return True
    return False


def is_connected_sub6(adj, vs, mask):
    """Exact BFS connectivity check on a 6-vertex induced subgraph."""
    visited = 1 << vs[0]
    queue = [vs[0]]
    while queue:
        u = queue.pop()
        nbrs = adj[u] & mask
        for w in vs:
            bit = 1 << w
            if (nbrs & bit) and not (visited & bit):
                visited |= bit
                queue.append(w)
    return visited == mask


def count_f26_f47_8(adj):
    """Independent exact count of induced copies of F26 and F47 in an 8-vertex graph.
    - F26: 6-vertex tree (connected, 5 edges) with degree sequence [1,1,1,2,2,3] where the
      deg-3 vertex is adjacent to ONE leaf (deg 1) and TWO deg-2 vertices (i.e. edges 01,02,05,13,45).
      Wait: verify unique 6-vertex tree with deg seq [1,1,1,2,2,3]:
      In a 6-vertex tree with one deg-3 vertex v and two deg-2 vertices u1,u2:
      Possible arm lengths from v summing to 5 are (1,1,3) [F26? Wait: arm lengths (1,2,2) has v adj to 1 leaf, 2 deg-2; arm lengths (1,1,3) has v adj to 2 leaves, 1 deg-2!].
      So we check the exact arm-length / neighbor-degree signature!
      In F26 = {01,02,05,13,45}: deg(0)=3 (nbrs 1[deg2],2[deg1],5[deg2]); deg(1)=2 (0,3); deg(5)=2 (0,4); deg(2)=deg(3)=deg(4)=1 -> arm lengths (1,2,2) -> deg-3 vertex has neighbor degrees [1,2,2]!
    - F47: C5 with one pendant leaf (connected, 6 edges, degree sequence [1,2,2,2,2,3], AND
      the unique cycle is a C5, equivalently the 5 vertices other than the leaf induce C5, i.e., all 5 have deg 2 in G - leaf!).
    """
    c26 = 0
    c47 = 0
    for a in range(8):
        for b in range(a + 1, 8):
            for c in range(b + 1, 8):
                for d in range(c + 1, 8):
                    for e in range(d + 1, 8):
                        for f in range(e + 1, 8):
                            vs = (a, b, c, d, e, f)
                            mask = (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e) | (1 << f)
                            odeg = [(adj[v] & mask).bit_count() for v in vs]
                            sdeg = sorted(odeg)
                            ssum = sum(sdeg)
                            if ssum == 10 and sdeg == [1, 1, 1, 2, 2, 3]:
                                if is_connected_sub6(adj, vs, mask):
                                    # Find unique deg-3 vertex and check its neighbor degrees == [1, 2, 2]
                                    v3 = vs[odeg.index(3)]
                                    ndegs = sorted(odeg[k] for k in range(6) if (adj[v3] >> vs[k]) & 1)
                                    if ndegs == [1, 2, 2]:
                                        c26 += 1
                            elif ssum == 12 and sdeg == [1, 2, 2, 2, 2, 3]:
                                if is_connected_sub6(adj, vs, mask):
                                    # Remove unique leaf and verify remaining 5 vertices induce a 2-regular connected graph (C5)
                                    v1 = vs[odeg.index(1)]
                                    mask5 = mask ^ (1 << v1)
                                    vs5 = [v for v in vs if v != v1]
                                    if all((adj[v] & mask5).bit_count() == 2 for v in vs5):
                                        c47 += 1
    return c26, c47


def fixed_point_ldlt_int(M, n, S_L):
    """Pure integer fixed-point LDL^T factorization."""
    S2 = S_L * S_L
    L = [[0] * n for _ in range(n)]
    D = [0] * n
    for j in range(n):
        acc = 0
        Lj = L[j]
        for k in range(j):
            lk = Lj[k]
            if lk:
                acc += (lk * lk * D[k]) // S2
        dj = M[j][j] - acc
        if dj <= 0:
            return False, None, None
        D[j] = dj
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
            if num >= 0:
                Li[j] = (num + half_dj) // dj
            else:
                Li[j] = -((-num + half_dj) // dj)
    return True, L, D


def verify_block_worker(task):
    """Independent exact integer verification of one type block."""
    label, n, M, eta, sl_exp = task
    S_L = 10 ** sl_exp
    S2 = S_L * S_L
    # Step 1: Compute fixed-point integer LDL^T of (M - eta * I)
    M_shift = [row[:] for row in M]
    for i in range(n):
        M_shift[i][i] -= eta
    ok, L, D = fixed_point_ldlt_int(M_shift, n, S_L)
    if not ok:
        return (label, n, False, "LDLT_FAIL")
    for k in range(n):
        if D[k] <= 0:
            return (label, n, False, "NONPOS_D")

    # Step 2: Verify exact integer identity E = S_L^2 * M - L diag(D) L^T is strictly diagonally dominant!
    off_abs = [0] * n
    diag_E = [0] * n
    for i in range(n):
        Li = L[i]
        Mi = M[i]
        s = 0
        for k in range(i + 1):
            lik = Li[k]
            if lik:
                s += D[k] * lik * lik
        eii = S2 * Mi[i] - s
        if eii <= 0:
            return (label, n, False, "NONPOS_E_DIAG")
        diag_E[i] = eii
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

    min_ratio = None
    for i in range(n):
        if diag_E[i] <= off_abs[i]:
            return (label, n, False, f"GERSH_FAIL_ROW_{i}")
        r = diag_E[i] // max(1, off_abs[i])
        if min_ratio is None or r < min_ratio:
            min_ratio = r
    return (label, n, True, f"PASS_RATIO_GE_{min_ratio}x")


def load_flags_binary_pure(path, has_aut_cnt):
    """Pure stdlib binary parser for flags_n8_k024.bin / flags_n8_k6.bin (zero numpy)."""
    types_out = []
    with open(path, "rb") as fp:
        n_types, n8 = struct.unpack("<2i", fp.read(8))
        assert n8 == 12346
        for _ in range(n_types):
            if has_aut_cnt:
                nf, den, _aut_cnt = struct.unpack("<3i", fp.read(12))
            else:
                nf, den = struct.unpack("<2i", fp.read(8))
            nnz = struct.unpack("<Q", fp.read(8))[0]
            raw = fp.read(nnz * 12)
            # Record format: int32 g, uint16 a, uint16 b, uint32 cnt (12 bytes)
            types_out.append((nf, den, nnz, raw))
    return types_out


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "petersen_n8_bh_barrier_exact_q.json"
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    t0 = time.monotonic_ns()

    with open(cert_path, "r") as fp:
        cert = json.load(fp)
    W = int(cert["W"])
    assert W > 0, "W must be positive"
    X_int_map = {int(k): int(v) for k, v in cert["X_int_nonzero"].items()}
    assert len(X_int_map) > 0

    # 1. Read graphs_n8.bin purely with struct and independently verify bull/house-free & F26/F47 counts!
    with open("graphs_n8.bin", "rb") as fp:
        counts = struct.unpack("<9i", fp.read(36))
        n8 = counts[8]
        assert n8 == 12346
        for s in range(1, 8):
            fp.seek(counts[s] * 4, 1)
        graphs8 = struct.unpack(f"<{n8}I", fp.read(n8 * 4))
        cnt26_file = fp.read(n8)
        cnt47_file = fp.read(n8)

    X_int = [0] * n8
    total_X = 0
    sum_26 = 0
    sum_47 = 0
    for g, xg in X_int_map.items():
        assert 0 <= g < n8, f"Bad graph id {g}"
        assert xg > 0, f"Non-positive weight at g={g}"
        adj = decode_colex_8(graphs8[g])
        assert not has_bull_or_house_8(adj), f"Graph g={g} contains induced bull or house!"
        c26, c47 = count_f26_f47_8(adj)
        assert c26 == cnt26_file[g], f"F26 count mismatch at g={g}: {c26} != {cnt26_file[g]}"
        assert c47 == cnt47_file[g], f"F47 count mismatch at g={g}: {c47} != {cnt47_file[g]}"
        X_int[g] = xg
        total_X += xg
        sum_26 += xg * c26
        sum_47 += xg * c47

    assert total_X == W, f"Sum mismatch: {total_X} != {W}"
    rhs = 480 * 28 * W
    lhs26 = 11111 * sum_26
    lhs47 = 11111 * sum_47
    assert lhs26 > rhs, "F26 strict excess FAILED"
    assert lhs47 > rhs, "F47 strict excess FAILED"
    print(f"[CHECK 1 PASS] Support={len(X_int_map)} graphs (100% bull-free & house-free, independent adj check).")
    print(f"[CHECK 2 PASS] Exact integer sum == W ({len(str(W))} digits).")
    print(f"[CHECK 3 PASS] Strict F26 excess in Z: lhs26 - rhs > 0 ({len(str(lhs26 - rhs))} digits).")
    print(f"[CHECK 4 PASS] Strict F47 excess in Z: lhs47 - rhs > 0 ({len(str(lhs47 - rhs))} digits).")

    # 2. Load ALL 170 flag tables purely with struct and assemble exact integer moment matrices
    types024 = load_flags_binary_pure("flags_n8_k024.bin", False)
    types_k6 = load_flags_binary_pure("flags_n8_k6.bin", True)
    assert len(types024) == 14 and len(types_k6) == 156

    block_params = cert["block_params"]
    tasks = []
    zero_blocks = 0
    rec_unpack = struct.Struct("<iHHI").iter_unpack

    for kind, tlist in (("k024", types024), ("k6", types_k6)):
        for tid, (nf, den, nnz, raw) in enumerate(tlist):
            label = f"{kind}_t{tid}"
            # Collect all nonzero contributions from X_int[g] > 0
            entries = []
            used_flags = set()
            for g, a, b, cnt in rec_unpack(raw):
                xg = X_int[g]
                if xg:
                    entries.append((a, b, xg * cnt))
                    used_flags.add(a)
                    used_flags.add(b)
            if not entries:
                zero_blocks += 1
                continue
            idx = sorted(used_flags)
            m = len(idx)
            inv_idx = {f: pos for pos, f in enumerate(idx)}
            M = [[0] * m for _ in range(m)]
            for a, b, w in entries:
                ia = inv_idx[a]
                ib = inv_idx[b]
                if ia == ib:
                    M[ia][ia] += 2 * w
                else:
                    M[ia][ib] += w
                    M[ib][ia] += w
            bp = block_params[label]
            assert bp["dim"] >= m, f"Block {label} active dim {m} exceeds certified dim {bp['dim']}"
            # Note: if X_int support is a subset of all bh graphs, m <= bp["dim"];
            # any zero row/col inside a PSD matrix remains PSD! We certify directly on active dim m!
            tasks.append((label, m, M, int(bp["eta"]), int(bp["sl_exp"])))

    assert len(tasks) + zero_blocks == 170
    print(f"[CHECK 5 PREP] All 170 types parsed purely in Z: {len(tasks)} active blocks + {zero_blocks} identically-zero blocks.")

    tasks_sorted = sorted(tasks, key=lambda x: -x[1])
    passed = 0
    failed = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for label, m, ok, msg in ex.map(verify_block_worker, tasks_sorted):
            if ok:
                passed += 1
            else:
                failed += 1
                print(f"  [FAIL] {label} (m={m}): {msg}")

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    assert failed == 0 and passed == len(tasks), f"Verification failed on {failed} blocks!"
    print(f"[CHECK 6 PASS] ALL {passed}/{len(tasks)} active blocks + {zero_blocks} zero blocks = 170/170 types")
    print(f"               VERIFIED 100% EXACTLY PSD IN Z (LDL^T + strict Gershgorin) in {elapsed_ms} ms!")
    print("THEOREM CERTIFIED: SDP_8(F) >= SDP_8^{bull,house-free}(F) > 480/11111 for BOTH F26 and F47!")


if __name__ == "__main__":
    main()
