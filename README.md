# PC-761: Weighted $L^2$ Stability, Sharp $O(\varepsilon^2)$ Regularization Bias, and Sub-Critical Point-Charge Scaling ($\gamma < 1/3$) for Relativistic Vlasov–Maxwell Dynamics

**Author:** Bo Chen (University of Hong Kong)

## Scope Summary

This package advances Physics Commons **`PC-761`** (*Microscopic mean-field limit for point charges with relativistic Maxwell fields*), accompanied by a complete **Lean 4.35.0 + Mathlib** formalization (`submission/Solution.lean`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) passing `lake comparator` against the unmodified official `Challenge.lean` scoped milestone `regularized_maxwell_characteristic_field_stability`:

1. **Weighted $L^2$ Characteristic–Field Grönwall Stability (`Theorem 1`, machine-verified in `submission/Solution.lean` as `regularized_maxwell_characteristic_field_stability`)**:
   Establishes the cutoff-free balanced $L^2(\mu) \times L^2(\mathbb{R}^3)$ Grönwall stability bound
   $$\mathcal{D}_{\varepsilon, M}(s_1, s_2; t) \le \exp\bigl(\Gamma_{\varepsilon, M} t\bigr)\,\mathcal{D}_{\varepsilon, M}(s_1, s_2; 0) \qquad \forall t \in [0, T]$$
   for coupled relativistic characteristics and Maxwell fields with radial quartic profile $\chi_\varepsilon(x) = \frac{105}{32\pi\varepsilon^3}(1 - |x|^2/\varepsilon^2)_+^2$, optimal balancing position weight $w_{\varepsilon, M} = \sqrt{(1 + \sqrt{2}M)\|D\chi_\varepsilon\|_{L^2}}$, and growth rate $\Gamma_{\varepsilon, M} = \max(w_{\varepsilon, M} + (1 + M)\|\chi_\varepsilon\|_{L^2}, \sqrt{2}\|\chi_\varepsilon\|_{L^2})$, without requiring any spatial decay hypothesis at infinity beyond $C^1(\mathbb{R}^3) \cap L^2(\mathbb{R}^3)$.
2. **Sharp $O(\varepsilon^2)$ Continuum Regularization Bias (`Theorem 2`, resolving Lazarovici 2016 Remarks 5.4(2))**:
   Proves that solutions $(f^\varepsilon, E^\varepsilon, B^\varepsilon)$ of the $\varepsilon$-regularized relativistic Vlasov–Maxwell PDE converge to classical solutions $(f, E, B)$ of the unregularized system at the sharp rate $O(\varepsilon^2)$ uniformly on $[0, T]$ in $H^3(\mathbb{R}^6) \times H^3(\mathbb{R}^3)^2$, $L^\infty$, and all Wasserstein metrics $W_p$ ($p \in [1, \infty]$) without $\varepsilon^{-1}$ derivative loss, and proves optimality of the exponent $2$.
3. **Sub-Critical Combined Mean-Field and Vanishing-Cutoff Limit $\gamma < 1/3$ and Deterministic $\gamma > 1/3$ Self-Density Blowup (`Theorem 3`)**:
   For $N$ extended charges of vanishing radius $r_N = N^{-\gamma}$ with the exact quartic profile $\chi \in C^{1,1}_c(\mathbb{R}^3) = W^{2,\infty}_c(\mathbb{R}^3)$ of `Challenge.lean`, combines an exact harmonic spherical-mean decomposition of the homogeneous Coulomb wave propagator, a backward light-cone bi-Lipschitz variance bound ($O(r_N^{-2})$ range and $O(r_N^{-1})$ variance), and a two-level $4\mathrm{D}$ spacetime-grid Maxwell time-Lipschitz bridge to prove quantitative propagation of chaos across the entire sub-critical regime $\gamma \in (0, \frac{1}{3})$ (achieving combined field error $O(N^{-2/5 + o(1)})$ at $\gamma = \frac{1}{5}$ and expanding the Official Entry Point $\gamma < \frac{1}{12}$ of Lazarovici `arXiv:1602.07251` fourfold), while proving deterministic self-density blowup $\|\rho_{r_N}[\mu_t^N]\|_{L^\infty} \ge \frac{105}{32\pi}N^{3\gamma - 1} \to +\infty$ for all $\gamma > \frac{1}{3}$. Because the unregularized point-charge regime $r_N = 0$ (and $\gamma \ge \frac{1}{3}$) remains open, this submission claims `partial result`.

---

## Package Inventory

| File | Description |
|---|---|
| `PROOF.md` | Complete, uncompressed analytical proofs of Theorems 1, 2, and 3, exact quartic profile constants, and regime comparison table |
| `paper.tex`, `paper.pdf` | Publication-grade LaTeX manuscript and compiled PDF (zero timestamps/machine metadata, 0 warnings, 0 bad boxes) |
| `paper/main.tex`, `paper/main.pdf` | Canonical manuscript mirror in `paper/` |
| `submission/Solution.lean` | Standalone Lean 4.35.0 + Mathlib formal proof resolving official `regularized_maxwell_characteristic_field_stability` |
| `lean/Challenge.lean`, `lean/Solution.lean` | Unmodified official challenge module and formal solution inside reproducible Lake project |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | Reproducible Lean `v4.35.0` configuration pointing to upstream GitHub `leanprover-community/mathlib4` (`v4.35.0`) |
| `check_lean.sh`, `lean_verification.log` | End-to-end Lean build (`-DwarningAsError=true`), forbidden-token check, `#print axioms` audit, and `lake comparator` verification |
| `verify_pc761.py`, `check_output.txt` | **100% pure Python 3 standard-library** (`python3 -I -B -W error`) numerical & analytical verification suite (Suites 1–5, including 3-particle + 343-mode 3D Fourier Maxwell–Lorentz RK4 simulation and 6 adversarial negative tamper controls) |
| `AI_TRAJECTORY.md`, `trace/session_trace.jsonl` | Sanitized AI trajectory summary and chronological session event log |
| `SHA256SUMS` | SHA-256 checksums of all package files |

---

## Clean-Room Reproduction

```bash
# 1. Pure Python 3 standard-library analytical, ODE & quadrature verification (zero external dependencies)
/usr/bin/python3 -I -B -W error verify_pc761.py

# 2. Lean 4.35.0 compilation (-DwarningAsError=true), #print axioms audit, and lake comparator check
./check_lean.sh
```
