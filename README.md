# Hardened Constant-Time `secp256k1` Jacobian ECDSA

**Author:** Andrés Sebastián Pirolo (ORCID: [0009-0004-3899-1222](https://orcid.org/0009-0004-3899-1222))  
**Concept DOI (Zenodo — Manuscript PDF, Executive Summary & LaTeX):** `10.5281/zenodo.24964109`  
**Companion Physical Seeder (NIST SP 800-90B v2.8):** `10.5281/zenodo.19622897` ([mesi-user-space-seeder-90b](https://github.com/lctrnc/mesi-user-space-seeder-90b))  
**Date:** December 8, 2026

## Dual Licensing
* **Manuscripts (`.pdf`, `.tex`, archived on Zenodo):** Creative Commons Attribution-NonCommercial-NoDerivatives 4.0 International (**CC BY-NC-ND 4.0**).
* **Source Code & Literal Logs (this repository):** **PolyForm Noncommercial License 1.0.0** *(commercial inquiries: `lctrnc1@gmail.com`)*.

---

## Key Empirical Results (Samsung Galaxy Z Fold8, `SM-F971B` / Snapdragon 8 Elite Gen 5 `SM8850`)

1. **Before vs. After `dudect` Timing Leakage Audit (Pinned Core 4, $N = 20{,}000$/class = $40{,}000$ interleaved traces/test):**
   * **Unhardened source-level branchless C++17 (`-O3`):** FAILED all 5 tests (`max|t| = 229.34–1,365.06`) due to compiler-reintroduced conditional branches and data-dependent multiplier timing.
   * **Hardened (`ct_barrier_u64` + `ARM64 FEAT_DIT: ENABLED`):** **6/6 PASS** (`max|t| = 0.73–2.44 <= 4.5` across `k=1`, 128-bit Minerva, `k=n-1`, 48-zero-nibble sparsity, `CT-DAA`, and full ECDSA signing), while positive control `JacVar` remained strongly detected (`max|t| = 2,906.59`).
2. **Hardened Throughput (`FEAT_DIT=ENABLED`, 31 interleaved reps, exact 97.1% CI, 1,024-byte exact L1 table):**
   * **1-Thread Core 4 (Performance):** `CT-4b+Hedged` = **`8,038.5 sigs/s`** (`124.4 µs`, `IQR = 7.6`, **`11.60×`** vs. Affine `692.9/s`); `ECDSA Verify` = **`4,797.4 verif/s`**.
   * **1-Thread Core 7 (Prime):** `CT-4b+Hedged` = **`11,485.3 sigs/s`** (`87.1 µs`, **`13.67×`** vs. Affine `840.1/s`); `ECDSA Verify` = **`6,896.4 verif/s`**.
   * **8-Thread Aggregate (8 CPUs):** `CT-4b+Hedged` = **`66,537.2 sigs/s`** (`[61,674.9, 68,540.4]`, **`12.39×`** vs. Affine `5,371.0/s`); `ECDSA Verify` = **`40,133.5 verif/s`** (`7.47×`).
3. **Self-Tested & Zero-OS-Entropy:** FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256, on-curve $G$/$2G$ and public-key checks, dedicated 10-mul `fe_sqr` (`73.31 M ops/s` vs. `66.78 M ops/s` `fe_mul`), independently cross-verified RFC 6979 vectors with BIP-146 low-$S$, Hedged RFC 6979 with online RCT/APT physical seed (`1.42 ms`, seed redacted), and volatile stack zeroization (`secure_zero`).

## Build & Reproduce
```bash
g++ -O3 -std=c++17 bc8j_ecdsa_hardened.cpp -o bc8j_hardened && ./bc8j_hardened
g++ -O3 -std=c++17 bc8j_dudect.cpp -o bc8j_dudect && ./bc8j_dudect
```

## Repository Contents
* `bc8j_ecdsa_hardened.cpp` — Hardened constant-time C++17 `secp256k1` ECDSA engine + benchmark suite.
* `bc8j_dudect.cpp` — `dudect` Welch's $t$-test timing leakage audit harness.
* `results_bc8j_hardened.txt` — Literal hardened benchmark log (`SM-F971B` / `SM8850`, `FEAT_DIT=ENABLED`).
* `results_bc8j_dudect_ct.txt` — Literal hardened `dudect` 6/6 PASS log.
* `results_bc8j_dudect_unhardened.txt` — Literal unhardened `dudect` FAIL log (ablation).
* `README.md` — This documentation.
