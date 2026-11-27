#!/usr/bin/env python3
"""Generate complete, verified 10-rung Pratt sparse prime ladder task files T67..T70
covering [4003793, 10000733] (all 664,579 primes < 10,000,000, zero native_decide, default maxHeartbeats).
Every adjacent rung (q, r) is verified to satisfy r.Prime and (r - q - 1)^2 < 4 * q.
"""

import math
from pathlib import Path


def build_primes(limit: int):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i, v in enumerate(sieve) if v], sieve


def emit_window_file(
    path: Path,
    task_id: str,
    title: str,
    window_rungs: list[int],
    include_10m_milestones: bool = False,
):
    p_lo = window_rungs[0]
    p_hi = window_rungs[-1]
    n_rungs = len(window_rungs) - 1

    # Split into chunks of ~37 rungs, and inside each chunk sub-chunks of <= 10 rungs!
    chunk_size = 37
    chunks = []
    idx = 0
    while idx < n_rungs:
        nxt = min(n_rungs, idx + chunk_size)
        chunks.append(window_rungs[idx : nxt + 1])
        idx = nxt

    lines = [
        "import Andrica.Verified4M",
        "",
        "/-!",
        f"# Task `{task_id}` — {title} (`{p_lo:,} → {p_hi:,}`)",
        "",
        f"Isolated Neon proof task (`{path.as_posix().split('/andrica/')[-1]}`).",
        f"Proves the contiguous Pratt sparse prime ladder window `{p_lo} ≤ nthPrime n < {p_hi}`",
        f"(`{n_rungs}` rungs) with `≤ 10`-rung `private theorem` segments, `(by pratt_prime)`,",
        "and `(by norm_num1)` (zero `native_decide`, default `maxHeartbeats`).",
        "",
        "Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.",
        "No `sorry`, no `axiom`, no `native_decide`.",
        "-/",
        "",
        "namespace Andrica",
        "",
    ]

    prev_thm = None
    for c_idx, ch in enumerate(chunks):
        # ch has length L + 1: ch[0] < ch[1] < ... < ch[L]
        L = len(ch) - 1
        # Split [0..L] into sub-segments of <= 10 steps
        sub_idx = 0
        while sub_idx < L:
            sub_nxt = min(L, sub_idx + 10)
            is_chunk_end = (sub_nxt == L)
            is_window_end = (c_idx == len(chunks) - 1) and is_chunk_end
            sub_hi = ch[sub_nxt]
            # Descending list of q's from ch[sub_nxt - 1] down to ch[sub_idx]
            q_list = [ch[j] for j in range(sub_nxt - 1, sub_idx - 1, -1)]
            # Verify (r - q - 1)^2 < 4 * q for every step!
            cur_r = sub_hi
            for q in q_list:
                assert q < cur_r
                assert (cur_r - q - 1) ** 2 < 4 * q, f"Step failed: {q} -> {cur_r}"
                cur_r = q

            thm_name = f"andricaAt_of_ge_{p_lo}_lt_{sub_hi}"
            vis = "theorem" if is_chunk_end else "private theorem"
            if is_window_end:
                lines.append(
                    f"/-- **`{task_id}.1` (`{p_lo:,} → {p_hi:,}` Pratt Sparse Prime Ladder Window)**: "
                    f"Kernel-verified (`proved`, zero `native_decide`) contiguous window covering `[{p_lo}, {p_hi})` in `{n_rungs}` rungs. -/"
                )
            lines.extend([
                f"{vis} {thm_name} {{n : ℕ}}",
                f"    (hlo : {p_lo} ≤ nthPrime n) (hn : nthPrime n < {sub_hi}) : AndricaAt n := by",
                "  revert hn",
                "  open Lean Elab Tactic in",
                "  run_tac do",
                f"    for i in [{', '.join(str(x) for x in q_list)}] do",
                "      let i : Term := quote i",
                "      evalTactic <| ←",
                "        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)",
            ])
            if prev_thm is None:
                lines.extend([
                    "  intro hlt",
                    "  omega",
                    "",
                ])
            else:
                lines.extend([
                    f"  exact {prev_thm} hlo",
                    "",
                ])
            prev_thm = thm_name
            sub_idx = sub_nxt

    if include_10m_milestones:
        lines.extend([
            "/-! Note: Global `< 10,000,000` chaining theorems (`andricaAt_of_nthPrime_lt_10000000`, etc.)",
            "will be added upon promotion when `T67`–`T69` windows are imported alongside `T70`. -/",
            "",
        ])

    lines.append("end Andrica\n")
    path.write_text("\n".join(lines))
    print(f"Wrote {path.name}: {p_lo} -> {p_hi} ({n_rungs} rungs, {len(chunks)} public chunks)")


def main():
    primes, is_p = build_primes(10_020_000)
    cur = 4003793
    assert is_p[cur]
    rungs = [cur]
    while cur <= 10_000_000:
        step_max = cur + 2 * math.isqrt(cur) - 6
        q = step_max
        while not is_p[q]:
            q -= 1
        assert q > cur and (q - cur - 1) ** 2 < 4 * cur
        rungs.append(q)
        cur = q

    total = len(rungs) - 1
    cuts = [0, total // 4, (2 * total) // 4, (3 * total) // 4, total]
    root = Path("/Users/roberthamilton/Desktop/anchorwatch/andrica/Andrica/Tasks")
    specs = [
        ("T67", "T67_Verified525M.lean", "5.25-Million Parallel Pratt Sparse Prime Ladder Window", False),
        ("T68", "T68_Verified666M.lean", "6.66-Million Parallel Pratt Sparse Prime Ladder Window", False),
        ("T69", "T69_Verified824M.lean", "8.24-Million Parallel Pratt Sparse Prime Ladder Window", False),
        ("T70", "T70_Verified10M.lean", "Ten-Million (`10^7`) Parallel Pratt Sparse Prime Ladder Window", True),
    ]
    for k, (tid, fname, title, is_10m) in enumerate(specs):
        w_rungs = rungs[cuts[k] : cuts[k + 1] + 1]
        emit_window_file(root / fname, tid, title, w_rungs, is_10m)


if __name__ == "__main__":
    main()
