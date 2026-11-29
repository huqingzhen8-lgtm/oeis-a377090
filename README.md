# Surjectivity and Logarithmic Deviation of OEIS A377090

Complete unconditional proofs and an exact rational-arithmetic counterexample certification for two conjectures on [OEIS A377090](https://oeis.org/A377090).

## Sequence Definition

The sequence **A377090** starts at $a_0 = 0$. For each $n \ge 1$, $a_n$ is the unvisited integer of smallest absolute value such that $|a_n - a_{n-1}|$ is prime, breaking ties in favor of the positive integer.

- **Sloane's Surjectivity Conjecture (Apr 30, 2025):** Every integer eventually appears in A377090.
- **Hasler's Logarithmic Deviation Conjecture (Feb 21, 2025):** Letting $\Delta_n := |a_n| - n/2$ (signed distance, e.g., $\Delta_3 = -1/2$ for $a_3 = 1$) and $\delta_n := |\Delta_n| = \lvert\,\lvert a_n\rvert - n/2\,\rvert \ge 0$, it was conjectured that $\delta_n = O(\log n)$ and probably $\delta_n < 2\log(n+2)$ for all $n \ge 0$ (verified empirically up to $n = 10^5$).

## Main Results

1. **Surjectivity holds unconditionally (Theorem 1 & Theorem 2):**
   Every integer appears in A377090 exactly once ($V = \{a_n : n \ge 0\} = \mathbb{Z}$). Moreover, for any finite prefix $S_n = \{a_0, \dots, a_n\}$, the smallest unvisited radius $k_n = \min\{|h| : h \in \mathbb{Z} \setminus S_n\}$ satisfies
   $$k_n \ge \frac{c_1 n}{(\log n)^4}$$
   for all sufficiently large $n$ and an absolute constant $c_1 > 0$ (proved via an omitted-point greedy barrier and classical binary Goldbach mean-square bounds).

2. **Logarithmic bounds fail infinitely often (Theorem 3):**
   For any pair of consecutive primes $p < q$, separating $\Delta_n$ into positive and negative excursions $D_+ := \max_{[p,q]}\max(\Delta_n, 0)$ and $D_- := \max_{[p,q]}\max(-\Delta_n, 0)$ yields the asymmetric bound
   $$D_+ + D_- \ge \frac{q - p}{4}, \qquad\text{whence}\qquad \max_{p \le n \le q} \delta_n \ge \frac{q - p}{8}.$$
   By Westzynthius's large prime-gap theorem (and Bertrand's postulate $q < 2p$),
   $$\limsup_{n \to \infty} \frac{\delta_n}{\log(n+2)} = \infty.$$

3. **Earliest counterexample to $\delta_n < 2\log(n+2)$:**
   The inequality first fails at **$n = 370313$**, where $a_{370313} = -185183$, $\Delta_{370313} = +26.5$, and
   $$\delta_{370313} = 26.5 > 2\log(370315) \approx 25.64421855.$$
   The earliest negative violation occurs inside the same prime gap at **$n = 370320$**, where $a_{370320} = 185132$ and $\Delta_{370320} = -28.0$.

## Prime-Gap Mechanism Around $n = 370313$

The earliest violation lies inside the large prime gap $[p, q] = [370261, 370373]$ of width $112$. Throughout $370261 \le n \le 370317$, all $57$ consecutive terms stay negative until the walk crosses zero via the exact prime step $q = 370373$ at $n = 370318$, after which all $56$ terms for $370318 \le n \le 370373$ remain positive:

| Index $n$ | Term $a_n$ | Step | Signed $\Delta_n$ | $|\Delta_n|$ | Bound $2\log(n+2)$ | Feature |
|---:|---:|---:|---:|---:|---:|---|
| 370309 | -185180 | 2 | +25.5 | 25.5 | 25.64419694 | Closest prior near-miss |
| 370312 | -185181 | 2 | +25.0 | 25.0 | 25.64421315 | Preceding term |
| 370313 | -185183 | 2 | +26.5 | 26.5 | 25.64421855 | **First violation** |
| 370314 | -185185 | 2 | +28.0 | 28.0 | 25.64422395 | Positive peak ($D_+$) |
| 370317 | -185186 | 2 | +27.5 | 27.5 | 25.64424015 | Last negative term in gap |
| 370318 | +185187 | 370373 | +28.0 | 28.0 | 25.64424555 | Sign flip (step $= q$) |
| 370320 | +185132 | 2 | -28.0 | 28.0 | 25.64425635 | **First negative violation ($D_-$)** |

## Repository Contents

- [`formalization/`](formalization/) — Lean 4 + Mathlib4 (`v4.36.0`) formalization (8 files, `3,713` lines; zero `sorry`, zero custom `axiom` declarations, zero `native_decide`): kernel-proved combinatorial/deviation lemmas and 51 pre-violation bounds, typed external interfaces for Goldbach/Westzynthius in asymptotic theorems, and the verified executable `a377090_cert` scanning `0..370340`.
- [`paper/A377090_Surjectivity_and_Logarithmic_Deviation.pdf`](paper/A377090_Surjectivity_and_Logarithmic_Deviation.pdf) — Full 13-page standalone English manuscript with complete proofs, explicit Chebyshev/prefix constants, reproducibility instructions, and Lean 4 mapping tables.
- [`paper/a377090_proof.tex`](paper/a377090_proof.tex) — Portable LaTeX source (`article` class; compiles cleanly with `pdflatex`, `xelatex`, `lualatex`, or `tectonic`).
- [`verify_a377090.py`](verify_a377090.py) — Standalone Python 3 verification script using exact trial division and adaptive exact rational Taylor brackets for $e$ (no floating-point rounding in inequality checks).
- [`cross_verify_a377090.py`](cross_verify_a377090.py) — Independent sieve-of-Eratosthenes cross-verification script across `0..370340` (`SHA-256 = 1a76112e02ee428e503de5365a34f864bdbb79b6eb380dae4e32cab4061b69fe`).
- [`LICENSE`](LICENSE) — MIT License.

## Reproducing the Numerical Certification

Requires Python 3 (standard library only, no third-party packages):

```bash
python3 verify_a377090.py && python3 cross_verify_a377090.py
```

Expected output:

```text
last (370313, -185183); first logarithmic violation (370313, -185183, 53)
deviation 26.5; bound 25.644218547556
```

To generate all terms up to $n = 370340$ on `stdout` (verified term-for-term against an independent sieve implementation and against the OEIS b-file [`b377090.txt`](https://oeis.org/A377090/b377090.txt) for $0 \le n \le 10000$):

```bash
python3 verify_a377090.py 370340 dump > a377090_0_370340.txt
```

## Building the Paper from Source

```bash
cd paper
tectonic a377090_proof.tex
# or: pdflatex a377090_proof.tex && pdflatex a377090_proof.tex
```

## Lean 4 Formalization

A machine-checked **Lean 4.36.0 + Mathlib4 (`v4.36.0`)** formalization is provided in [`formalization/`](formalization/), with **zero `sorry`s**, **zero custom `axiom` declarations**, and **zero `native_decide`**.

Because Mathlib `v4.36.0` already includes `Chebyshev.pi_ge` and Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), Chebyshev prime-counting bounds and Bertrand's postulate are proved internally inside Lean. Only two external theorems from analytic number theory are represented as explicit typed `structure` hypotheses (`GoldbachMeanSquareInput` and `WestzynthiusInput`):

| Module | Proved Results | External Structure Hypothesis |
|---|---|---|
| [`A377090/Basic.lean`](formalization/A377090/Basic.lean) | Sequence definition `a377090`, injectivity, prime adjacent steps, divergence `|a(n)| → ∞`, Lemma 1.1 (`omitted_neighbors_card_le`) | None |
| [`A377090/AnalyticInputs.lean`](formalization/A377090/AnalyticInputs.lean) | Bertrand's postulate, Chebyshev bounds, `weightedGoldbachCount_le_goldbachCount_mul_log_sq`, Lemma 1.2 (`goldbach_uniform_lower_bound`) | Defines `GoldbachMeanSquareInput` (log-weighted), `WestzynthiusInput` |
| [`A377090/Surjectivity.lean`](formalization/A377090/Surjectivity.lean) | Theorem 1 (`a377090_surjective`, `a377090_bijective`) | `GoldbachMeanSquareInput` |
| [`A377090/PrefixCoverage.lean`](formalization/A377090/PrefixCoverage.lean) | Lemma 3.1 (`maxPrefixRadius_bounds`), Theorem 2 (`prefix_coverage_lower_bound`), independent surjectivity (`a377090_surjective_of_prefix_coverage`) | `GoldbachMeanSquareInput` (independent of `Surjectivity.lean`) |
| [`A377090/PrimeGaps.lean`](formalization/A377090/PrimeGaps.lean) | Lemma 4.1 (`prime_gap_signed_sum_lower_bound`, `prime_gap_deviation_lower_bound`) and Corollary 4.2 (`deviation_div_log_unbounded`) | None (Lemma 4.1); `WestzynthiusInput` (Corollary 4.2) |
| [`A377090/Certification.lean`](formalization/A377090/Certification.lean) | Rational Taylor soundness (`coarse68_25_certifies_bound`), kernel-checked 51 pre-violation `d` entries (`earliest_51_bounds_certified`), violation at `n = 370313`, prime gap `[370261, 370373]` | None |
| [`A377090/TraceVerifier.lean`](formalization/A377090/TraceVerifier.lean) | Generator equivalence `genTerm_eq_a377090`, kernel `decide` prefix `0..40` (`prefix_0_40_kernel_verified`, `signed_deviation_at_3`), and verified binary `a377090_cert` through `n = 370340` | None |

To build and verify locally (using precompiled Mathlib `.olean` cache):

```bash
cd formalization
lake exe cache get
lake build
lake exe a377090_cert
```

Running `#print axioms` on all exported main theorems confirms they depend solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

## References

- OEIS Foundation Inc., *Entry A377090*, https://oeis.org/A377090
- R. C. Vaughan, *On Goldbach's problem*, Acta Arith. **22** (1972), 21–48 (p. 22), https://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2213.pdf
- E. Westzynthius, *Über die Verteilung der Zahlen, die zu den $n$ ersten Primzahlen teilerfremd sind*, Comment. Phys.-Math. Soc. Sci. Fenn. **5** (1931), 1–37
- K. Ford, B. Green, S. Konyagin, and T. Tao, *Large gaps between consecutive prime numbers*, Ann. of Math. (2) **183** (2016), 935–974 (pp. 935–936), https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p04-p.pdf

## Acknowledgments and AI Disclosure

This repository was initiated, curated, and released by **Qingzhen Hu**. The proof constructions, English exposition, LaTeX typesetting, Lean 4 formalization, and computational verification scripts were generated with AI assistance throughout. All arguments in the paper are written out in full and verifiable line by line (modulo standard cited results in analytic number theory); the earliest numerical counterexample is certified independently in exact rational arithmetic via `verify_a377090.py`, and the main theorems and certifications are formalized in Lean 4 + Mathlib4 under `formalization/`.
