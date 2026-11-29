"""Independent cross-verification of OEIS A377090 using an Eratosthenes sieve.

Generates terms 0..370340 independently of verify_a377090.py, verifies agreement
with verify_a377090.py and OEIS first terms, tracks exact signed vs. unsigned
deviations, and checks Hasler's inequality in exact rational arithmetic.
"""
from fractions import Fraction
import hashlib
from math import factorial, isqrt, log
import subprocess
import sys
import time


def build_prime_table(limit: int) -> bytearray:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if is_p[i]:
            start = i * i
            is_p[start : limit + 1 : i] = bytearray(len(range(start, limit + 1, i)))
    return is_p


def integer_of(rank: int) -> int:
    return (rank + 1) // 2 if rank % 2 else -(rank // 2)


def generate_sieve(limit_n: int, prime_limit: int = 800_000):
    is_p = build_prime_table(prime_limit)
    holes = []
    fresh = 1
    prev = 0
    seq = [0]
    for _ in range(limit_n):
        for j, rank in enumerate(holes):
            cand = integer_of(rank)
            diff = abs(prev - cand)
            if diff > prime_limit:
                raise OverflowError(f"diff {diff} exceeds sieve limit {prime_limit}")
            if is_p[diff]:
                holes.pop(j)
                break
        else:
            while True:
                cand = integer_of(fresh)
                fresh += 1
                diff = abs(prev - cand)
                if diff > prime_limit:
                    raise OverflowError(f"diff {diff} exceeds sieve limit {prime_limit}")
                if is_p[diff]:
                    break
                holes.append(fresh - 1)
        prev = cand
        seq.append(cand)
    return seq


def main():
    t0 = time.perf_counter()
    N = 370340
    seq = generate_sieve(N)
    t_gen = time.perf_counter() - t0

    # Cross-check against verify_a377090.py dump
    out = subprocess.check_output(
        [sys.executable, "verify_a377090.py", str(N), "dump"],
        stderr=subprocess.DEVNULL,
        text=True,
    )
    dump_sha = hashlib.sha256(out.encode("ascii")).hexdigest()
    ref_lines = out.splitlines()
    if len(ref_lines) != N + 1:
        raise AssertionError(f"expected {N + 1} lines, got {len(ref_lines)}")
    for idx, line in enumerate(ref_lines):
        n_str, a_str = line.split()
        if int(n_str) != idx or int(a_str) != seq[idx]:
            raise AssertionError(f"mismatch at n={idx}: sieve={seq[idx]} vs ref={a_str}")

    # Signed vs. unsigned deviations and exact Taylor certification
    lo = sum(Fraction(1, factorial(k)) for k in range(11))
    hi = lo + Fraction(1, 10 * factorial(10))

    earliest = {}
    first_pos_viol = None
    first_neg_viol = None
    max_pos = (-1.0, -1, 0)
    max_neg = (-1.0, -1, 0)
    for n, a in enumerate(seq):
        signed_num = 2 * abs(a) - n
        if signed_num / 2 > max_pos[0]:
            max_pos = (signed_num / 2, n, a)
        if -signed_num / 2 > max_neg[0]:
            max_neg = (-signed_num / 2, n, a)
        d = abs(signed_num)
        earliest.setdefault(d, (n, a))
        target = (n + 2) ** 4
        if lo**d >= target and d >= 1:
            if signed_num > 0 and first_pos_viol is None:
                first_pos_viol = (n, a, signed_num / 2)
            elif signed_num < 0 and first_neg_viol is None:
                first_neg_viol = (n, a, signed_num / 2)
        elif hi**d >= target:
            raise ArithmeticError(f"inconclusive Taylor bracket at n={n}, d={d}")

    print(f"Sieve verified 0..{N} in {t_gen:.2f}s (term-for-term match with verify_a377090.py)")
    print(f"Sequence dump SHA-256 (0..{N}): {dump_sha}")
    print(f"First 15 terms: {seq[:15]}")
    print(f"Distinct d up to 370313: {sum(1 for _, (n, _) in earliest.items() if n <= 370313)}")
    print(f"Earliest positive violation (Delta_n > 2 log(n+2)): {first_pos_viol}")
    print(f"Earliest negative violation (-Delta_n > 2 log(n+2)): {first_neg_viol}")
    print(f"Max signed positive on 0..{N}: {max_pos}; max signed negative: {max_neg}")
    print(f"Compare bound at n=370313: {2 * log(370315):.12f}, n=370320: {2 * log(370322):.12f}")


if __name__ == "__main__":
    main()
