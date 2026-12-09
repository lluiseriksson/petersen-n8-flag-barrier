/*
 * build_interior_u_bh.c
 * Computes exact integer blow-up distribution u_bh over BULL-FREE & HOUSE-FREE graphons:
 *   Uniform blow-ups (BOTH diag_edge = 0 and diag_edge = 1, since neither bull nor house
 *   has true or false twins -> strictly preserves bull-free & house-free!) of ALL
 *   bull-free & house-free 7-vertex graphs!
 * Saves u_interior_bh_n8.bin!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    int n;
    uint8_t adj[8];
    int n_classes;
    int cls_size[8];
    int cls_verts[8][8];
    int perm[8];
    uint32_t best;
    int has_best;
    int aut_cnt;
    int count_aut;
} CanonCtx;

static void canon_dfs(CanonCtx *ctx, int pos, int cls_idx, int in_cls_pos, uint8_t used_mask, uint32_t partial_code) {
    int n = ctx->n;
    if (pos == n) {
        if (!ctx->has_best || partial_code > ctx->best) {
            ctx->best = partial_code;
            ctx->has_best = 1;
            ctx->aut_cnt = 1;
        } else if (partial_code == ctx->best) {
            ctx->aut_cnt++;
        }
        return;
    }
    if (in_cls_pos == ctx->cls_size[cls_idx]) {
        canon_dfs(ctx, pos, cls_idx + 1, 0, used_mask, partial_code);
        return;
    }
    int sz = ctx->cls_size[cls_idx];
    uint8_t tried_twins = 0;
    for (int k = 0; k < sz; k++) {
        int v = ctx->cls_verts[cls_idx][k];
        if (used_mask & (1u << v)) continue;
        if (!ctx->count_aut && (tried_twins & (1u << v))) continue;
        ctx->perm[pos] = v;
        uint32_t next_code = partial_code;
        uint8_t av = ctx->adj[v];
        for (int i = 0; i < pos; i++) {
            next_code = (next_code << 1) | ((av >> ctx->perm[i]) & 1u);
        }
        if (ctx->has_best) {
            int rem_bits = (n * (n - 1) / 2) - ((pos + 1) * pos / 2);
            if (next_code < (ctx->best >> rem_bits)) continue;
        }
        if (!ctx->count_aut) {
            for (int k2 = k + 1; k2 < sz; k2++) {
                int u = ctx->cls_verts[cls_idx][k2];
                if (used_mask & (1u << u)) continue;
                uint8_t mask_out = (uint8_t)~((1u << v) | (1u << u));
                if ((ctx->adj[v] & mask_out) == (ctx->adj[u] & mask_out)) {
                    tried_twins |= (uint8_t)(1u << u);
                }
            }
        }
        canon_dfs(ctx, pos + 1, cls_idx, in_cls_pos + 1, (uint8_t)(used_mask | (1u << v)), next_code);
    }
}

static uint32_t canonicalize_fast(const uint8_t adj[8], int n, int *out_aut) {
    int edges2 = 0;
    for (int i = 0; i < n; i++) edges2 += __builtin_popcount((unsigned)adj[i]);
    if (edges2 == 0) { if (out_aut) *out_aut = 40320; return 0; }
    if (edges2 == n * (n - 1)) { if (out_aut) *out_aut = 40320; return (1u << (n*(n-1)/2)) - 1u; }
    uint64_t col[8];
    for (int i = 0; i < n; i++) col[i] = (uint64_t)__builtin_popcount((unsigned)adj[i]);
    for (int iter = 0; iter < 3; iter++) {
        uint64_t ncol[8];
        for (int i = 0; i < n; i++) {
            uint64_t degs[8]; int cnt = 0;
            for (int j = 0; j < n; j++) if ((adj[i] >> j) & 1u) degs[cnt++] = col[j];
            for (int a = 1; a < cnt; a++) {
                uint64_t key = degs[a]; int b = a - 1;
                while (b >= 0 && degs[b] > key) { degs[b + 1] = degs[b]; b--; }
                degs[b + 1] = key;
            }
            uint64_t h = col[i] * 1000003ULL + 17ULL;
            for (int a = 0; a < cnt; a++) h = h * 1315423911ULL ^ (degs[a] + 0x9e3779b97f4a7c15ULL);
            ncol[i] = h;
        }
        uint64_t uniq[8]; int nu = 0;
        for (int i = 0; i < n; i++) {
            int found = 0;
            for (int u = 0; u < nu; u++) if (uniq[u] == ncol[i]) { found = 1; break; }
            if (!found) uniq[nu++] = ncol[i];
        }
        for (int a = 1; a < nu; a++) {
            uint64_t key = uniq[a]; int b = a - 1;
            while (b >= 0 && uniq[b] > key) { uniq[b + 1] = uniq[b]; b--; }
            uniq[b + 1] = key;
        }
        for (int i = 0; i < n; i++)
            for (int u = 0; u < nu; u++) if (uniq[u] == ncol[i]) { col[i] = (uint64_t)u; break; }
        if (nu == n) break;
    }
    int cnts[8] = {0}, maxc = 0;
    for (int i = 0; i < n; i++) { cnts[col[i]]++; if ((int)col[i] > maxc) maxc = (int)col[i]; }
    int order[8], nc = 0;
    for (int c = 0; c <= maxc; c++) if (cnts[c] > 0) order[nc++] = c;
    for (int a = 1; a < nc; a++) {
        int key = order[a], b = a - 1;
        while (b >= 0 && (cnts[order[b]] > cnts[key] || (cnts[order[b]] == cnts[key] && order[b] < key))) {
            order[b + 1] = order[b]; b--;
        }
        order[b + 1] = key;
    }
    CanonCtx ctx;
    ctx.n = n; memcpy(ctx.adj, adj, 8); ctx.n_classes = nc; ctx.has_best = 0; ctx.best = 0; ctx.aut_cnt = 0;
    ctx.count_aut = (out_aut != NULL);
    for (int ci = 0; ci < nc; ci++) {
        int c = order[ci], k = 0;
        for (int v = 0; v < n; v++) if ((int)col[v] == c) ctx.cls_verts[ci][k++] = v;
        ctx.cls_size[ci] = k;
    }
    canon_dfs(&ctx, 0, 0, 0, 0, 0);
    if (out_aut) *out_aut = ctx.aut_cnt;
    return ctx.best;
}

static inline void decode_colex(uint32_t code, int n, uint8_t adj[8]) {
    memset(adj, 0, 8);
    int bit = n * (n - 1) / 2 - 1;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if ((code >> bit) & 1u) { adj[i] |= (uint8_t)(1u << j); adj[j] |= (uint8_t)(1u << i); }
            bit--;
        }
}

/* Exact check whether adj[0..n-1] contains an induced bull (deg seq 1,1,2,3,3) or house (2,2,2,3,3) */
static int has_bull_or_house(const uint8_t adj[8], int n) {
    for (int a = 0; a < n; a++)
      for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++)
          for (int d = c + 1; d < n; d++)
            for (int e = d + 1; e < n; e++) {
                uint8_t mask = (uint8_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e));
                int v[5] = {a, b, c, d, e};
                int deg[5], orig_deg[5];
                for (int i = 0; i < 5; i++) {
                    deg[i] = __builtin_popcount((unsigned)(adj[v[i]] & mask));
                    orig_deg[i] = deg[i];
                }
                int sum = deg[0] + deg[1] + deg[2] + deg[3] + deg[4];
                if (sum != 10 && sum != 12) continue;
                /* sort 5 elements */
                for (int i = 1; i < 5; i++) {
                    int key = deg[i], j = i - 1;
                    while (j >= 0 && deg[j] > key) { deg[j+1] = deg[j]; j--; }
                    deg[j+1] = key;
                }
                if (sum == 10 && deg[0]==1 && deg[1]==1 && deg[2]==2 && deg[3]==3 && deg[4]==3) return 1; /* bull (unique!) */
                if (sum == 12 && deg[0]==2 && deg[1]==2 && deg[2]==2 && deg[3]==3 && deg[4]==3) {
                    /* Distinguish house (deg-3 pair IS adjacent) from co-(K3+K2) (deg-3 pair is NON-adjacent)! */
                    int d3[2], k3 = 0;
                    for (int i = 0; i < 5; i++) if (orig_deg[i] == 3) d3[k3++] = v[i];
                    if ((adj[d3[0]] >> d3[1]) & 1u) return 1; /* house! */
                }
            }
    return 0;
}

static int bsearch_u32(const uint32_t *arr, int n, uint32_t key) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (arr[mid] == key) return mid;
        if (arr[mid] < key) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static const uint64_t FACT[9] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320};
static int n_comp = 0;
static uint8_t comps[8000][8];
static uint64_t comp_mult[8000];

static void gen_comps(int m, int idx, int rem, uint8_t cur[8], uint64_t denom_prod) {
    if (idx == m - 1) {
        cur[idx] = (uint8_t)rem;
        memcpy(comps[n_comp], cur, 8);
        comp_mult[n_comp] = FACT[8] / (denom_prod * FACT[rem]);
        n_comp++;
        return;
    }
    for (int c = 0; c <= rem; c++) {
        cur[idx] = (uint8_t)c;
        gen_comps(m, idx + 1, rem - c, cur, denom_prod * FACT[c]);
    }
}

int main(void) {
    FILE *fp = fopen("graphs_n8.bin", "rb");
    if (!fp) return 1;
    int counts[9];
    if (fread(counts, sizeof(int), 9, fp) != 9) return 1;
    uint32_t *graphs[9] = {0};
    for (int s = 1; s <= 8; s++) {
        graphs[s] = malloc((size_t)counts[s] * sizeof(uint32_t));
        if (fread(graphs[s], sizeof(uint32_t), counts[s], fp) != (size_t)counts[s]) return 1;
    }
    fclose(fp);
    int n8 = counts[8];

    uint8_t *is_bh8 = calloc(n8, 1);
    int n_bh8 = 0;
    for (int g = 0; g < n8; g++) {
        uint8_t adj[8];
        decode_colex(graphs[8][g], 8, adj);
        if (!has_bull_or_house(adj, 8)) { is_bh8[g] = 1; n_bh8++; }
    }
    printf("Total bull-free & house-free 8-vertex graphs: %d / %d\n", n_bh8, n8);

    /* Uniform blow-ups (diag=0 and diag=1) of ALL bull-free & house-free 7-vertex graphs! */
    n_comp = 0;
    uint8_t cur[8] = {0};
    gen_comps(7, 0, 8, cur, 1);
    uint64_t *bh7_num = calloc(n8, sizeof(uint64_t));
    uint64_t sum_bh7 = 0;
    int n_bh7 = 0;
    for (int h = 0; h < counts[7]; h++) {
        uint8_t hadj[8];
        decode_colex(graphs[7][h], 7, hadj);
        if (has_bull_or_house(hadj, 7)) continue;
        n_bh7++;
        for (int diag_edge = 0; diag_edge <= 1; diag_edge++) {
            for (int ci = 0; ci < n_comp; ci++) {
                int part[8], k = 0;
                for (int p = 0; p < 7; p++)
                    for (int r = 0; r < comps[ci][p]; r++) part[k++] = p;
                uint8_t adj[8] = {0};
                for (int i = 0; i < 8; i++)
                    for (int j = i + 1; j < 8; j++) {
                        int e = (part[i] == part[j]) ? diag_edge : ((hadj[part[i]] >> part[j]) & 1);
                        if (e) { adj[i] |= (uint8_t)(1u << j); adj[j] |= (uint8_t)(1u << i); }
                    }
                if (has_bull_or_house(adj, 8)) { fprintf(stderr, "BUG: created bull/house!\n"); return 1; }
                uint32_t cc = canonicalize_fast(adj, 8, NULL);
                int gid = bsearch_u32(graphs[8], n8, cc);
                if (gid < 0 || !is_bh8[gid]) { fprintf(stderr, "BUG: bad gid!\n"); return 1; }
                bh7_num[gid] += comp_mult[ci];
                sum_bh7 += comp_mult[ci];
            }
        }
    }
    int supp_bh7 = 0;
    for (int g = 0; g < n8; g++) if (bh7_num[g] > 0) supp_bh7++;
    printf("Bull/house-free 7-vertex graphs: %d, exact sum = %llu (expected %llu), support = %d / %d\n",
           n_bh7, (unsigned long long)sum_bh7, (unsigned long long)(2 * n_bh7) * 5764801ULL, supp_bh7, n_bh8);

    FILE *out = fopen("u_interior_bh_n8.bin", "wb");
    fwrite(&n8, sizeof(int), 1, out);
    fwrite(&sum_bh7, sizeof(uint64_t), 1, out);
    fwrite(bh7_num, sizeof(uint64_t), n8, out);
    fwrite(is_bh8, sizeof(uint8_t), n8, out);
    fclose(out);
    printf("Saved u_interior_bh_n8.bin cleanly!\n");
    return 0;
}
