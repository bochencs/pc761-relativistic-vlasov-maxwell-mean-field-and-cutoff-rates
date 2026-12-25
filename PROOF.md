# Complete Mathematical Proofs for PC-761: Microscopic Mean-Field Limit, Sharp $O(\varepsilon^2)$ Regularization Bias, and Sub-Critical Point-Charge Scaling ($\gamma < 1/3$) for Relativistic Vlasov–Maxwell Dynamics

**Author:** Bo Chen (University of Hong Kong)

## 1. Problem Formulation, Exact Quartic Profile Identities, and Overview of Main Results

We study the microscopic $N$-particle approximation and regularized continuum limit of the three-dimensional relativistic Vlasov–Maxwell system in units where particle mass, elementary charge, and the speed of light equal unity ($m = e = c = 1$). For momentum $p \in \mathbb{R}^3$, the relativistic velocity is
$$v(p) := \frac{p}{\sqrt{1 + |p|^2}} \in B(0, 1). \tag{1.1}$$
For regularization radius $\varepsilon > 0$, let $\chi : \mathbb{R}^3 \to [0, \infty)$ be the compactly supported radial quartic profile specified in the official `PC-761` formal specification (`Challenge.lean`),
$$\chi(y) := \frac{105}{32\pi}\bigl(1 - |y|^2\bigr)_+^2, \qquad \chi_\varepsilon(x) := \varepsilon^{-3}\chi\Bigl(\frac{x}{\varepsilon}\Bigr) = \frac{105}{32\pi\varepsilon^3}\Bigl(1 - \frac{|x|^2}{\varepsilon^2}\Bigr)_+^2, \tag{1.2}$$
where $u_+ := \max(0, u)$.

Given a probability space $(\Omega, \mathcal{F}, \mu)$ indexing characteristics $a \in \Omega$, a coupled characteristic–field trajectory $s = (Q, P, E, B)$ on $[0, T]$ with $Q_t, P_t \in L^2(\Omega, \mu; \mathbb{R}^3)$ and $E_t, B_t \in C^1(\mathbb{R}^3; \mathbb{R}^3) \cap L^2(\mathbb{R}^3; \mathbb{R}^3)$ evolves according to the Hamiltonian regularized relativistic Maxwell–Lorentz system:
$$\begin{aligned}
\partial_t Q_t(a) &= v\bigl(P_t(a)\bigr), \\
\partial_t P_t(a) &= (\chi_\varepsilon * E_t)\bigl(Q_t(a)\bigr) + v\bigl(P_t(a)\bigr) \times (\chi_\varepsilon * B_t)\bigl(Q_t(a)\bigr), \\
\partial_t E_t(x) &= (\nabla_x \times B_t)(x) - J_\varepsilon[s](t, x), \\
\partial_t B_t(x) &= -(\nabla_x \times E_t)(x), \\
(\nabla_x \cdot E_t)(x) &= \rho_\varepsilon[s](t, x), \qquad (\nabla_x \cdot B_t)(x) = 0,
\end{aligned} \tag{1.3}$$
where time derivatives hold in the strong $L^2(\mu)$ and $L^2(\mathbb{R}^3)$ topologies on $[0, T]$, and the regularized charge and current densities are
$$\rho_\varepsilon[s](t, x) := \int_\Omega \chi_\varepsilon\bigl(x - Q_t(a)\bigr)\,d\mu(a), \qquad J_\varepsilon[s](t, x) := \int_\Omega \chi_\varepsilon\bigl(x - Q_t(a)\bigr)\,v\bigl(P_t(a)\bigr)\,d\mu(a). \tag{1.4}$$
When $(\Omega, \mu) = (\{1, \dots, N\}, \frac{1}{N}\sum_{i=1}^N \delta_i)$, (1.3) is the exact microscopic $N$-particle Abraham–Lorentz–Maxwell dynamics of extended charges of radius $\varepsilon$ without self-energy divergence; when $(\Omega, \mu) = (\mathbb{R}^6, f_0(x, \xi)\,dx\,d\xi)$ and $(Q_t, P_t)$ is the volume-preserving characteristic flow starting from $(Q_0(x, \xi), P_t|_{t=0}(x, \xi)) = (x, \xi)$, the pushforward density $f^\varepsilon(t) = (Q_t, P_t)_\# f_0$ solves the $\varepsilon$-regularized relativistic Vlasov–Maxwell PDE:
$$\begin{aligned}
\partial_t f^\varepsilon + v(\xi)\cdot\nabla_x f^\varepsilon + \Bigl((\chi_\varepsilon * E^\varepsilon) + v(\xi)\times(\chi_\varepsilon * B^\varepsilon)\Bigr)\cdot\nabla_\xi f^\varepsilon &= 0, \\
\partial_t E^\varepsilon = \nabla_x \times B^\varepsilon - \chi_\varepsilon * j[f^\varepsilon], \qquad \partial_t B^\varepsilon &= -\nabla_x \times E^\varepsilon, \\
\nabla_x \cdot E^\varepsilon = \chi_\varepsilon * \rho[f^\varepsilon], \qquad \nabla_x \cdot B^\varepsilon &= 0,
\end{aligned} \tag{1.5}$$
with $\rho[f](t, x) := \int_{\mathbb{R}^3} f(t, x, \xi)\,d\xi$ and $j[f](t, x) := \int_{\mathbb{R}^3} v(\xi) f(t, x, \xi)\,d\xi$. Setting $\chi_\varepsilon * g \mapsto g$ in (1.5) recovers the unregularized classical relativistic Vlasov–Maxwell system for $(f, E, B)$.

### Summary of Main Theorems

1. **Theorem 1 (Weighted $L^2$ Characteristic–Field Grönwall Stability — Machine-Verified Scoped Milestone `PC000761.regularized_maxwell_characteristic_field_stability`):** For every probability measure $\mu$, cutoff $\varepsilon > 0$, horizon $T > 0$, reference field bound $M \ge 0$, and pair of strong $L^2$ solutions $s_1, s_2$ of (1.3) satisfying $\sup_{t \in [0, T]} (\|E_{2,t}\|_{L^2}^2 + \|B_{2,t}\|_{L^2}^2)^{1/2} \le M$, the balanced state distance
   $$\mathcal{D}_{\varepsilon, M}(s_1, s_2; t) := w_{\varepsilon, M}\|Q_{1,t} - Q_{2,t}\|_{L^2(\mu)} + \|P_{1,t} - P_{2,t}\|_{L^2(\mu)} + \Bigl(\|E_{1,t} - E_{2,t}\|_{L^2(\mathbb{R}^3)}^2 + \|B_{1,t} - B_{2,t}\|_{L^2(\mathbb{R}^3)}^2\Bigr)^{1/2}$$
   with optimal balancing weight $w_{\varepsilon, M} := \sqrt{(1 + \sqrt{2}M)\|D\chi_\varepsilon\|_{L^2(\mathbb{R}^3)}}$ and growth rate $\Gamma_{\varepsilon, M} := \max\bigl(w_{\varepsilon, M} + (1 + M)\|\chi_\varepsilon\|_{L^2(\mathbb{R}^3)},\, \sqrt{2}\|\chi_\varepsilon\|_{L^2(\mathbb{R}^3)}\bigr)$ obeys
   $$\mathcal{D}_{\varepsilon, M}(s_1, s_2; t) \le \exp\bigl(\Gamma_{\varepsilon, M} t\bigr)\,\mathcal{D}_{\varepsilon, M}(s_1, s_2; 0) \qquad \forall t \in [0, T], \tag{1.6}$$
   without requiring any spatial decay hypothesis at infinity beyond $E_{i,t}, B_{i,t} \in C^1(\mathbb{R}^3) \cap L^2(\mathbb{R}^3)$. This theorem is formalized from first principles with zero `sorry` and standard axioms only in `submission/Solution.lean` (`lean/Solution.lean`), passing the official `lake comparator` verifier.

2. **Theorem 2 (Sharp $O(\varepsilon^2)$ Continuum Regularization Bias in $H^3$, $L^\infty$, and $W_p$ for All $p \in [1, \infty]$):** Let $(f, E, B) \in C([0, T]; H^5(\mathbb{R}^6) \times H^5(\mathbb{R}^3)^2)$ be a classical solution of the unregularized relativistic Vlasov–Maxwell system on $[0, T]$ with compact initial phase-space support $\operatorname{supp} f_0 \subset B(0, R_0) \times B(0, P_0)$. Then there exist $\varepsilon_0 > 0$ and $C > 0$ depending only on $(T, R_0, P_0, \|(f, E, B)\|_{L^\infty([0, T]; H^5)})$ such that for every $\varepsilon \in (0, \varepsilon_0]$, the regularized system (1.5) with initial data $(f_0, \chi_\varepsilon * E_0, B_0)$ admits a unique classical solution $(f^\varepsilon, E^\varepsilon, B^\varepsilon)$ on the full interval $[0, T]$ satisfying
   $$\sup_{t \in [0, T]}\Bigl(\|f^\varepsilon(t) - f(t)\|_{H^3(\mathbb{R}^6)} + \|E^\varepsilon(t) - E(t)\|_{H^3(\mathbb{R}^3)} + \|B^\varepsilon(t) - B(t)\|_{H^3(\mathbb{R}^3)}\Bigr) \le C\varepsilon^2, \tag{1.7}$$
   and, simultaneously across all Wasserstein exponents $p \in [1, \infty]$,
   $$\sup_{t \in [0, T]} W_p\bigl(f^\varepsilon(t), f(t)\bigr) \le \sup_{t \in [0, T]} W_\infty\bigl(f^\varepsilon(t), f(t)\bigr) \le C\varepsilon^2. \tag{1.8}$$
   Moreover, the exponent $2$ in $O(\varepsilon^2)$ is sharp for every non-stationary smooth solution whenever $\int_{\mathbb{R}^3} |y|^2\chi(y)\,dy > 0$. This provides a complete quantitative resolution of Lazarovici (2016, `arXiv:1602.07251`, Remarks 5.4(2)).

3. **Theorem 3 (Combined Mean-Field and Vanishing-Cutoff Limit down to $\gamma < 1/3$ and Deterministic Blowup for $\gamma > 1/3$):** Take $r_N = N^{-\gamma}$ with $\varepsilon = r_N$ in the microscopic $N$-particle system (1.3) for the exact quartic profile $\chi$ of (1.2) (or any radial unit-mass $\chi \in W^{2,\infty}_c(\overline{B(0, 1)})$ with $\chi \ge 0$ and $\chi(0) > 0$). Let $Z_0 = (q_i^0, p_i^0)_{i=1}^N \sim f_0^{\otimes N}$ be i.i.d. samples from $f_0 \in C^2_c(\mathbb{R}^6) \cap H^5(\mathbb{R}^6)$, with Gauss-compatible initial fields $E^N(0) = E_0^b - \nabla(G * \chi^{r_N} * \rho[\mu_0^N[Z_0]])$ and $B^N(0) = B_0^b$, where $(E_0^b, B_0^b) \in H^5(\mathbb{R}^3)^2$ are divergence-free and $G(y) = (4\pi|y|)^{-1}$. Let $(f, E, B)$ be the unregularized classical relativistic Vlasov–Maxwell solution on $[0, T]$ with initial data $(f_0, E_0^b - \nabla(G * \rho[f_0]), B_0^b)$.
   - **(a)–(c) Sub-critical convergence for all $\gamma \in (0, \frac{1}{3})$:** For every $\gamma \in (0, \frac{1}{3})$ and every $\delta \in (0, \frac{1}{2}(1 - 3\gamma))$, there exist constants $C, c, \eta > 0$ independent of $N$ and an initial high-probability event $\mathcal{G}_N \subset \mathbb{R}^{6N}$ with $\mathbb{P}_0(\mathcal{G}_N) \ge 1 - C\exp(-c N^\eta)$ on which, uniformly across all continuous times $t \in [0, T]$:
     $$\sup_{t \in [0, T]} W_\infty\bigl(\mu_t^N[Z_0],\, \overline{\mu}_t^N[Z_0]\bigr) \le C N^{-\frac{1}{2}(1 - \gamma) + \delta}, \qquad \sup_{t \in [0, T]} W_p\bigl(\mu_t^N[Z_0],\, f(t)\bigr) \le C N^{-\min(\frac{1}{6},\, 2\gamma) + \delta} \quad (\forall p \in [1, 2]), \tag{1.9a}$$
     and for the macroscopic electromagnetic fields $\mathcal{E}^N := \chi^{r_N} * E^N$, $\mathcal{B}^N := \chi^{r_N} * B^N$ on $B_{R_T}$ ($R_T := R_0 + T + 2$) and every test observable $\varphi \in W^{1,\infty}(\mathbb{R}^6)$ with $\|\varphi\|_{W^{1,\infty}} \le 1$,
     $$\sup_{t \in [0, T]}\Bigl(\|\mathcal{E}^N(t) - E(t)\|_{L^\infty(B_{R_T})} + \|\mathcal{B}^N(t) - B(t)\|_{L^\infty(B_{R_T})} + \Bigl|\int_{\mathbb{R}^6}\varphi\,d\mu_t^N[Z_0] - \int_{\mathbb{R}^6}\varphi f(t)\,dz\Bigr|\Bigr) \le C\Bigl(N^{-\frac{1}{2}(1 - \gamma) + \delta} + N^{-2\gamma}\Bigr), \tag{1.9b}$$
     where $\overline{\mu}_t^N[Z_0]$ is the empirical measure of $N$ i.i.d. reference trajectories of the $r_N$-regularized Vlasov–Maxwell flow starting from $Z_0$. At the optimal balance $\gamma = \frac{1}{5} \in (0, \frac{1}{3})$, the combined microscopic-to-unregularized-PDE field error (1.9b) achieves rate $O(N^{-2/5 + o(1)})$, while $W_2(\mu_t^N[Z_0], f(t))$ achieves the optimal $6\mathrm{D}$ empirical rate $O(N^{-1/6 + o(1)})$ across the entire interval $\gamma \in [\frac{1}{12}, \frac{1}{3})$. This expands the admissible polynomial cutoff range fourfold from the Official Entry Point $\gamma < \frac{1}{12}$ of Lazarovici (`arXiv:1602.07251`) to the full sub-critical three-dimensional particle-spacing threshold $\gamma < \frac{1}{3}$.
   - **(d) Sharp structural breakdown for $\gamma > \frac{1}{3}$:** For every $\gamma > \frac{1}{3}$, every $N \ge 1$, every configuration $Z \in \mathbb{R}^{6N}$, and every $t \ge 0$, the microscopic regularized charge density blows up deterministically at every particle center:
     $$\bigl\|\rho_{r_N}[\mu_t^N[Z]]\bigr\|_{L^\infty(\mathbb{R}^3)} \ge \rho_{r_N}[\mu_t^N[Z]]\bigl(Q_{1,t}\bigr) \ge \frac{\chi(0)}{N r_N^3} = \chi(0)\,N^{3\gamma - 1} \xrightarrow[N \to \infty]{} +\infty. \tag{1.10}$$
     Consequently, $\gamma_* = \frac{1}{3}$ is the exact threshold for uniform $L^\infty$ boundedness of the empirical smeared charge and current densities.

---

### Lemma 1.1 (Exact Analytical Constants and $C^{1,1}_c = W^{2,\infty}_c$ Regularity of the Quartic Profile)

For the quartic profile $\chi$ and rescaled family $\chi_\varepsilon$ ($0 < \varepsilon < \infty$) defined in (1.2):

1. **Mass, $L^2$ norm, gradient $L^2$ norm, and second moment:**
   $$\int_{\mathbb{R}^3} \chi_\varepsilon(x)\,dx = 1, \quad \|\chi_\varepsilon\|_{L^2(\mathbb{R}^3)}^2 = \frac{35}{22\pi\varepsilon^3}, \quad \|\nabla\chi_\varepsilon\|_{L^2(\mathbb{R}^3)}^2 = \frac{35}{2\pi\varepsilon^5}, \quad \int_{\mathbb{R}^3} |x|^2\chi_\varepsilon(x)\,dx = \frac{\varepsilon^2}{3}. \tag{1.11}$$
2. **$C^{1,1}_c(\mathbb{R}^3) = W^{2,\infty}_c(\mathbb{R}^3)$ boundary regularity without surface delta measures:** The unit profile $\chi$ lies in $C^{1,1}_c(\mathbb{R}^3) = W^{2,\infty}_c(\mathbb{R}^3)$ with $\operatorname{supp}\chi = \overline{B(0, 1)}$, classical gradient
   $$\nabla\chi(y) = -\frac{105}{8\pi}\bigl(1 - |y|^2\bigr)_+ y \qquad (\forall y \in \mathbb{R}^3), \tag{1.12}$$
   and essentially bounded weak Hessian
   $$D^2\chi(y) = \mathbf{1}_{\{|y| < 1\}}\frac{105}{8\pi}\Bigl(2 y \otimes y - (1 - |y|^2) I_3\Bigr) \in L^\infty_c(\mathbb{R}^3; \mathbb{R}^{3\times 3}), \qquad \|D^2\chi\|_{L^\infty(\mathbb{R}^3; \mathrm{op})} = \frac{105}{4\pi}. \tag{1.13}$$
3. **Ball-occupancy derivative bound up to second order:** For every $\varepsilon > 0$, every Borel probability measure $\nu$ on $\mathbb{R}^3$, and every multi-index $\alpha \in \mathbb{N}_0^3$ with $|\alpha| \le 2$, $\chi_\varepsilon * \nu \in W^{2,\infty}(\mathbb{R}^3)$ satisfies
   $$\|D^\alpha(\chi_\varepsilon * \nu)\|_{L^\infty(\mathbb{R}^3)} \le \|D^\alpha\chi\|_{L^\infty(\mathbb{R}^3)}\,\varepsilon^{-|\alpha| - 3}\,\sup_{x \in \mathbb{R}^3}\nu\bigl(B(x, \varepsilon)\bigr). \tag{1.14}$$

#### Proof of Lemma 1.1

**(1)** Passing to spherical coordinates $r = |x|$ and substituting $s = r^2 / \varepsilon^2 \in [0, 1]$ ($r^2\,dr = \frac{1}{2}\varepsilon^3 s^{1/2}\,ds$):
$$\int_{\mathbb{R}^3} \chi_\varepsilon(x)\,dx = 4\pi \frac{105}{32\pi\varepsilon^3} \cdot \frac{\varepsilon^3}{2}\int_0^1 s^{1/2}(1 - s)^2\,ds = \frac{105}{16}\,B\Bigl(\frac{3}{2}, 3\Bigr) = \frac{105}{16}\cdot\frac{\Gamma(3/2)\Gamma(3)}{\Gamma(9/2)} = \frac{105}{16}\cdot\frac{16}{105} = 1.$$
Similarly,
$$\|\chi_\varepsilon\|_{L^2}^2 = 4\pi\Bigl(\frac{105}{32\pi\varepsilon^3}\Bigr)^2 \frac{\varepsilon^3}{2}\int_0^1 s^{1/2}(1 - s)^4\,ds = \frac{11025}{512\pi\varepsilon^3}\,B\Bigl(\frac{3}{2}, 5\Bigr) = \frac{11025}{512\pi\varepsilon^3}\cdot\frac{256}{3465} = \frac{35}{22\pi\varepsilon^3},$$
and
$$\int_{\mathbb{R}^3} |x|^2\chi_\varepsilon(x)\,dx = 4\pi\frac{105}{32\pi\varepsilon^3}\cdot\frac{\varepsilon^5}{2}\int_0^1 s^{3/2}(1 - s)^2\,ds = \frac{105\varepsilon^2}{16}\,B\Bigl(\frac{5}{2}, 3\Bigr) = \frac{105\varepsilon^2}{16}\cdot\frac{16}{315} = \frac{\varepsilon^2}{3}.$$
Next, let $\phi(u) := u_+^2$. For $u > 0$, $\phi'(u) = 2u$; for $u < 0$, $\phi'(u) = 0$; at $u = 0$, $|\phi(h) - \phi(0) - 0\cdot h| = h_+^2 \le |h|^2 = o(|h|)$, so $\phi \in C^1(\mathbb{R})$ with $\phi'(u) = 2 u_+$. Composing with the smooth map $y \mapsto 1 - |y|^2$ yields $\chi \in C^1(\mathbb{R}^3)$ and (1.12). By scaling, $\nabla\chi_\varepsilon(x) = -\frac{105}{8\pi\varepsilon^5}(1 - |x|^2/\varepsilon^2)_+ x$, and the operator norm of the Fréchet derivative $D\chi_\varepsilon(x) = \langle \nabla\chi_\varepsilon(x), \cdot\rangle$ equals $|\nabla\chi_\varepsilon(x)|$. Hence
$$\|D\chi_\varepsilon\|_{L^2}^2 = \|\nabla\chi_\varepsilon\|_{L^2}^2 = 4\pi\Bigl(\frac{105}{8\pi\varepsilon^5}\Bigr)^2\frac{\varepsilon^5}{2}\int_0^1 s^{3/2}(1 - s)^2\,ds = \frac{11025}{32\pi\varepsilon^5}\cdot\frac{16}{315} = \frac{35}{2\pi\varepsilon^5}.$$

**(2)** By (1.12), $\nabla\chi(y) = 0$ on $\partial B(0, 1) = \{|y| = 1\}$ as well as on $\mathbb{R}^3 \setminus \overline{B(0, 1)}$. For every test function $\varphi \in C^\infty_c(\mathbb{R}^3)$ and indices $j, k \in \{1, 2, 3\}$, splitting $\mathbb{R}^3 = B(0, 1) \cup (\mathbb{R}^3 \setminus B(0, 1))$ and applying the divergence theorem on $B(0, 1)$ gives
$$-\int_{\mathbb{R}^3} \partial_k\chi(y)\,\partial_j\varphi(y)\,dy = -\int_{B(0, 1)} \partial_k\chi(y)\,\partial_j\varphi(y)\,dy = \int_{B(0, 1)} \partial_j\partial_k\chi(y)\,\varphi(y)\,dy - \int_{\partial B(0, 1)} \underbrace{\partial_k\chi(y)}_{=\,0}\varphi(y)\,\nu_j(y)\,dS(y).$$
Because the boundary trace $\partial_k\chi|_{\partial B(0, 1)}$ vanishes identically, the distributional second derivative contains no surface measure on $\partial B(0, 1)$ and equals the $L^\infty$ function in (1.13). For $|y| < 1$, the symmetric matrix $A(y) := 2 y \otimes y - (1 - |y|^2)I_3$ has eigenvalue $3|y|^2 - 1 \in [-1, 2)$ along $y$ (for $y \neq 0$) and eigenvalue $-(1 - |y|^2) \in [-1, 0)$ on $y^\perp$, so $\sup_{|y| < 1}\|A(y)\|_{\mathrm{op}} = \sup_{r \in [0, 1)} \max(|3r^2 - 1|, 1 - r^2) = 2$ (attained as $|y| \to 1^-$). Multiplying by $\frac{105}{8\pi}$ yields $\|D^2\chi\|_{L^\infty(\mathbb{R}^3; \mathrm{op})} = \frac{105}{4\pi}$, and by the fundamental theorem of calculus along line segments (approximating via standard mollifiers), $\|\nabla\chi(y_1) - \nabla\chi(y_2)\| \le \frac{105}{4\pi}\|y_1 - y_2\|$ for all $y_1, y_2 \in \mathbb{R}^3$.

**(3)** Since $D^\alpha\chi_\varepsilon(z) = \varepsilon^{-|\alpha| - 3}(D^\alpha\chi)(z/\varepsilon)$ is supported in $\overline{B(0, \varepsilon)}$ (strictly inside $B(0, \varepsilon)$ for $|\alpha| = 1, 2$, and vanishing outside $B(0, \varepsilon)$ for $\alpha = 0$ since $\chi = 0$ on $\partial B(0, 1)$), differentiating under the finite measure $\nu$ gives for a.e. $x \in \mathbb{R}^3$ (and every $x$ for $|\alpha| \le 1$):
$$\bigl|D^\alpha(\chi_\varepsilon * \nu)(x)\bigr| = \Bigl|\int_{B(x, \varepsilon)} D^\alpha\chi_\varepsilon(x - y)\,d\nu(y)\Bigr| \le \|D^\alpha\chi\|_{L^\infty}\,\varepsilon^{-|\alpha| - 3}\,\nu\bigl(B(x, \varepsilon)\bigr). \qquad \square$$

---

## 2. Proof of Theorem 1 (Scoped `Challenge.lean` Milestone: Weighted $L^2$ Characteristic–Field Stability)

We present the complete deductive proof of Theorem 1, matching our machine-verified Lean 4.35.0 formalization in `submission/Solution.lean` (`PC000761Proof` and `regularized_maxwell_characteristic_field_stability`).

### Lemma 2.1 (Sum-of-Squares Relativistic Velocity Contraction)

For all $p_1, p_2 \in \mathbb{R}^3$, $\|v(p_1)\| \le 1$ and
$$\|v(p_1) - v(p_2)\| \le \|p_1 - p_2\|. \tag{2.1}$$

#### Proof

Set $a := \|p_1\|$, $b := \|p_2\|$, $c := \langle p_1, p_2\rangle$, $A := \sqrt{1 + a^2} \ge 1$, and $B := \sqrt{1 + b^2} \ge 1$. Clearly $\|v(p_1)\| = a / A = \sqrt{a^2/(1 + a^2)} \le 1$. Next, $(A B)^2 - (1 + a b)^2 = (1 + a^2)(1 + b^2) - (1 + 2ab + a^2 b^2) = (a - b)^2 \ge 0$, so $A B \ge 1 + a b \ge 1 + c$ by Cauchy–Schwarz ($c \le ab$). Expanding norms and substituting $a^2 = A^2 - 1$ and $b^2 = B^2 - 1$ yields the exact polynomial Sum-of-Squares identity
$$\begin{aligned}
A^2 B^2\Bigl(\|p_1 - p_2\|^2 - \|v(p_1) - v(p_2)\|^2\Bigr)
&= A^2 B^2(a^2 + b^2 - 2c) - \bigl(B^2 a^2 + A^2 b^2 - 2 A B c\bigr) \\
&= (A^2 B^2 + 1)(A - B)^2 + 2 A B (A B - 1)(A B - 1 - c) \ge 0,
\end{aligned} \tag{2.2}$$
since $A \ge 1$, $B \ge 1$, $A B - 1 \ge 0$, and $A B - 1 - c \ge 0$. Dividing by $A^2 B^2 > 0$ and taking square roots proves (2.1). $\square$

### Lemma 2.2 (Cutoff-Free $L^2(\mathbb{R}^3)$ Curl Symmetry Without Boundary Decay Hypotheses)

Let $E, B \in C^1(\mathbb{R}^3; \mathbb{R}^3) \cap L^2(\mathbb{R}^3; \mathbb{R}^3)$ satisfy $\nabla \times E \in L^2(\mathbb{R}^3; \mathbb{R}^3)$ and $\nabla \times B \in L^2(\mathbb{R}^3; \mathbb{R}^3)$. Then
$$\int_{\mathbb{R}^3} \langle E(x), (\nabla \times B)(x)\rangle\,dx = \int_{\mathbb{R}^3} \langle (\nabla \times E)(x), B(x)\rangle\,dx. \tag{2.3}$$

#### Proof

First, let $g \in C^1_c(\mathbb{R}^3; \mathbb{R})$ have compact support $\operatorname{supp} g \subset \overline{B(0, R)}$ and let $e_i$ be the $i$-th standard basis vector. For $n \ge 1$, the difference quotient $q_n(x) := n\bigl(g(x + n^{-1}e_i) - g(x)\bigr)$ vanishes outside $\overline{B(0, R + 1)}$, satisfies $|q_n(x)| \le \|\nabla g\|_{L^\infty} \mathbf{1}_{\overline{B(0, R+1)}}(x) \in L^1(\mathbb{R}^3)$ by the mean value theorem, satisfies $\int_{\mathbb{R}^3} q_n(x)\,dx = 0$ by translation invariance of Lebesgue measure, and converges pointwise to $\partial_i g(x)$ as $n \to \infty$. By dominated convergence, $\int_{\mathbb{R}^3} \partial_i g(x)\,dx = 0$.

Next, choose a smooth radial cutoff $\eta_0 \in C^1_c(\mathbb{R}^3)$ satisfying $0 \le \eta_0 \le 1$, $\eta_0(x) = 1$ for $|x| \le 1$, and $\eta_0(x) = 0$ for $|x| \ge 2$, and set $\eta_k(x) := \eta_0\bigl(x/(k + 1)\bigr)$ for $k \in \mathbb{N}$. Then $0 \le \eta_k \le 1$, $\eta_k(x) \to 1$ for every $x \in \mathbb{R}^3$, and $\|\nabla\eta_k\|_{L^\infty} \le (k + 1)^{-1}\|\nabla\eta_0\|_{L^\infty}$. Define the vector field $F := B \times E$, i.e.,
$$F_1 = E_3 B_2 - E_2 B_3, \qquad F_2 = E_1 B_3 - E_3 B_1, \qquad F_3 = E_2 B_1 - E_1 B_2.$$
Because $E, B \in C^1(\mathbb{R}^3; \mathbb{R}^3)$, expanding the product rule term-by-term gives the pointwise identity
$$\sum_{i=1}^3 \partial_i F_i(x) = \langle E(x), (\nabla \times B)(x)\rangle - \langle (\nabla \times E)(x), B(x)\rangle =: \Delta(x). \tag{2.4}$$
For each $k \in \mathbb{N}$ and $i \in \{1, 2, 3\}$, $\eta_k F_i \in C^1_c(\mathbb{R}^3)$, so $\int_{\mathbb{R}^3} \partial_i(\eta_k F_i)\,dx = 0$. Summing over $i = 1, 2, 3$ and applying (2.4) yields
$$\int_{\mathbb{R}^3} \eta_k(x)\,\Delta(x)\,dx = -\sum_{i=1}^3 \int_{\mathbb{R}^3} \bigl(\partial_i \eta_k(x)\bigr)\,F_i(x)\,dx. \tag{2.5}$$
Since $E, B, \nabla \times E, \nabla \times B \in L^2(\mathbb{R}^3)$, Cauchy–Schwarz gives $\Delta \in L^1(\mathbb{R}^3)$ and $|F_i(x)| \le 2\|E(x)\|\,\|B(x)\| \in L^1(\mathbb{R}^3)$. As $k \to \infty$, dominated convergence (with majorant $|\Delta| \in L^1$) sends the left-hand side of (2.5) to $\int_{\mathbb{R}^3} \Delta(x)\,dx$, while the right-hand side satisfies
$$\Bigl|\sum_{i=1}^3 \int_{\mathbb{R}^3} (\partial_i\eta_k) F_i\,dx\Bigr| \le \frac{6\|\nabla\eta_0\|_{L^\infty}}{k + 1}\|E\|_{L^2}\|B\|_{L^2} \xrightarrow[k \to \infty]{} 0.$$
Hence $\int_{\mathbb{R}^3} \Delta(x)\,dx = 0$, proving (2.3). $\square$

### Lemma 2.3 (Translation $L^2$ Difference, Smoothed Field, Force, and Current Estimates)

Let $\varepsilon > 0$, $K_\varepsilon := \|\chi_\varepsilon\|_{L^2(\mathbb{R}^3)}$, and $S_\varepsilon := \|D\chi_\varepsilon\|_{L^2(\mathbb{R}^3)}$.

1. **Profile translation $L^2$ Lipschitz bound:** For all $y_1, y_2 \in \mathbb{R}^3$,
   $$\bigl\|\chi_\varepsilon(\cdot - y_1) - \chi_\varepsilon(\cdot - y_2)\bigr\|_{L^2(\mathbb{R}^3)} \le S_\varepsilon \|y_1 - y_2\|. \tag{2.6}$$
2. **Smoothed field pointwise and difference bounds:** For every $G \in L^2(\mathbb{R}^3; \mathbb{R}^3)$ and $y, y_1, y_2 \in \mathbb{R}^3$,
   $$\|(\chi_\varepsilon * G)(y)\| \le K_\varepsilon \|G\|_{L^2(\mathbb{R}^3)}, \qquad \|(\chi_\varepsilon * G)(y_1) - (\chi_\varepsilon * G)(y_2)\| \le S_\varepsilon \|G\|_{L^2(\mathbb{R}^3)}\,\|y_1 - y_2\|. \tag{2.7}$$
3. **Lorentz force $L^2(\mu)$ difference bound:** Under the hypotheses of Theorem 1, for every $t \in [0, T]$, let $\Delta Q_t := Q_{1,t} - Q_{2,t}$, $\Delta P_t := P_{1,t} - P_{2,t}$, $\Delta E_t := E_{1,t} - E_{2,t}$, $\Delta B_t := B_{1,t} - B_{2,t}$, and $\mathcal{F}_t := (\|\Delta E_t\|_{L^2}^2 + \|\Delta B_t\|_{L^2}^2)^{1/2}$. Set $F_{i,t}(a) := (\chi_\varepsilon * E_{i,t})(Q_{i,t}(a)) + v(P_{i,t}(a)) \times (\chi_\varepsilon * B_{i,t})(Q_{i,t}(a))$. Then $F_{1,t} - F_{2,t} \in L^2(\Omega, \mu; \mathbb{R}^3)$ and
   $$\|F_{1,t} - F_{2,t}\|_{L^2(\mu)} \le \sqrt{2} M S_\varepsilon \|\Delta Q_t\|_{L^2(\mu)} + K_\varepsilon M \|\Delta P_t\|_{L^2(\mu)} + \sqrt{2} K_\varepsilon \mathcal{F}_t. \tag{2.8}$$
4. **Current density $L^2(\mathbb{R}^3)$ membership and difference bound:** For every state $s_i$ with $Q_{i,t}, P_{i,t} \in L^2(\mu)$, $J_\varepsilon[s_i](t) \in L^2(\mathbb{R}^3; \mathbb{R}^3)$ and
   $$\bigl\|J_\varepsilon[s_1](t) - J_\varepsilon[s_2](t)\bigr\|_{L^2(\mathbb{R}^3)} \le S_\varepsilon \|\Delta Q_t\|_{L^2(\mu)} + K_\varepsilon \|\Delta P_t\|_{L^2(\mu)}. \tag{2.9}$$

#### Proof

**(1)** Since $\chi_\varepsilon \in C^1_c(\mathbb{R}^3)$, the fundamental theorem of calculus along $\theta \in [0, 1]$ gives
$$\chi_\varepsilon(x - y_1) - \chi_\varepsilon(x - y_2) = -\int_0^1 D\chi_\varepsilon\bigl(x - y_2 - \theta(y_1 - y_2)\bigr)(y_1 - y_2)\,d\theta.$$
Taking absolute values, squaring, applying Jensen's inequality on $[0, 1]$, and swapping integrals by Fubini–Tonelli gives
$$\int_{\mathbb{R}^3} \bigl|\chi_\varepsilon(x - y_1) - \chi_\varepsilon(x - y_2)\bigr|^2\,dx \le \|y_1 - y_2\|^2 \int_0^1 \int_{\mathbb{R}^3} \bigl\|D\chi_\varepsilon\bigl(x - y_2 - \theta(y_1 - y_2)\bigr)\bigr\|^2\,dx\,d\theta = S_\varepsilon^2 \|y_1 - y_2\|^2.$$

**(2)** Since $\chi_\varepsilon$ is radially symmetric ($\chi_\varepsilon(y - z) = \chi_\varepsilon(z - y)$) and translation preserves $\|\cdot\|_{L^2(\mathbb{R}^3)}$, Cauchy–Schwarz yields
$$\|(\chi_\varepsilon * G)(y)\| \le \int_{\mathbb{R}^3} \chi_\varepsilon(z - y)\|G(z)\|\,dz \le \|\chi_\varepsilon(\cdot - y)\|_{L^2}\|G\|_{L^2} = K_\varepsilon \|G\|_{L^2},$$
and similarly $\|(\chi_\varepsilon * G)(y_1) - (\chi_\varepsilon * G)(y_2)\| \le \|\chi_\varepsilon(\cdot - y_1) - \chi_\varepsilon(\cdot - y_2)\|_{L^2}\|G\|_{L^2} \le S_\varepsilon \|G\|_{L^2}\|y_1 - y_2\|$.

**(3)** At each $a \in \Omega$, write $q_i := Q_{i,t}(a)$, $p_i := P_{i,t}(a)$, $v_i := v(p_i)$, and decompose
$$\begin{aligned}
F_{1,t}(a) - F_{2,t}(a)
&= (\chi_\varepsilon * \Delta E_t)(q_1) + v_1 \times (\chi_\varepsilon * \Delta B_t)(q_1) \\
&\quad + \bigl((\chi_\varepsilon * E_{2,t})(q_1) - (\chi_\varepsilon * E_{2,t})(q_2)\bigr) + v_1 \times \bigl((\chi_\varepsilon * B_{2,t})(q_1) - (\chi_\varepsilon * B_{2,t})(q_2)\bigr) \\
&\quad + (v_1 - v_2) \times (\chi_\varepsilon * B_{2,t})(q_2).
\end{aligned}$$
Using $\|u \times w\| \le \|u\|\,\|w\|$, $\|v_1\| \le 1$, $\|v_1 - v_2\| \le \|p_1 - p_2\|$ (Lemma 2.1), and (2.7) gives the pointwise bound
$$\|F_{1,t}(a) - F_{2,t}(a)\| \le K_\varepsilon\bigl(\|\Delta E_t\|_{L^2} + \|\Delta B_t\|_{L^2}\bigr) + S_\varepsilon\bigl(\|E_{2,t}\|_{L^2} + \|B_{2,t}\|_{L^2}\bigr)\|q_1 - q_2\| + K_\varepsilon \|B_{2,t}\|_{L^2}\|p_1 - p_2\|.$$
By Cauchy–Schwarz in $\mathbb{R}^2$, $\|\Delta E_t\|_{L^2} + \|\Delta B_t\|_{L^2} \le \sqrt{2}\mathcal{F}_t$, $\|E_{2,t}\|_{L^2} + \|B_{2,t}\|_{L^2} \le \sqrt{2}(\|E_{2,t}\|_{L^2}^2 + \|B_{2,t}\|_{L^2}^2)^{1/2} \le \sqrt{2}M$, and $\|B_{2,t}\|_{L^2} \le M$. Taking the $L^2(\mu)$ norm over the probability space $(\Omega, \mu)$ (where $\|1\|_{L^2(\mu)} = 1$) and applying Minkowski's inequality gives (2.8).

**(4)** For any single state $s_i$, $\|J_\varepsilon[s_i](t, x)\|^2 \le \bigl(\int_\Omega \chi_\varepsilon(x - Q_{i,t}(a))\,d\mu(a)\bigr)^2 \le \int_\Omega \chi_\varepsilon(x - Q_{i,t}(a))^2\,d\mu(a)$ by Jensen's inequality on $(\Omega, \mu)$. Integrating over $x \in \mathbb{R}^3$ and applying Tonelli's theorem gives $\|J_\varepsilon[s_i](t)\|_{L^2(\mathbb{R}^3)}^2 \le \int_\Omega \|\chi_\varepsilon(\cdot - Q_{i,t}(a))\|_{L^2}^2\,d\mu(a) = K_\varepsilon^2 < \infty$. Next, split $J_\varepsilon[s_1](t, x) - J_\varepsilon[s_2](t, x) = J_A(x) + J_B(x)$, where
$$J_A(x) := \int_\Omega \bigl(\chi_\varepsilon(x - Q_{1,t}(a)) - \chi_\varepsilon(x - Q_{2,t}(a))\bigr)\,v\bigl(P_{1,t}(a)\bigr)\,d\mu(a), \quad J_B(x) := \int_\Omega \chi_\varepsilon(x - Q_{2,t}(a))\bigl(v(P_{1,t}(a)) - v(P_{2,t}(a))\bigr)\,d\mu(a).$$
By $\|v(P_{1,t}(a))\| \le 1$, Jensen's inequality on $(\Omega, \mu)$, Tonelli's theorem, and (2.6),
$$\|J_A\|_{L^2(\mathbb{R}^3)}^2 \le \int_{\mathbb{R}^3}\int_\Omega \bigl|\chi_\varepsilon(x - Q_{1,t}(a)) - \chi_\varepsilon(x - Q_{2,t}(a))\bigr|^2\,d\mu(a)\,dx \le S_\varepsilon^2 \int_\Omega \|Q_{1,t}(a) - Q_{2,t}(a)\|^2\,d\mu(a) = S_\varepsilon^2 \|\Delta Q_t\|_{L^2(\mu)}^2.$$
Similarly, by $\|v(P_{1,t}(a)) - v(P_{2,t}(a))\| \le \|P_{1,t}(a) - P_{2,t}(a)\|$, Jensen's inequality, and Tonelli's theorem,
$$\|J_B\|_{L^2(\mathbb{R}^3)}^2 \le \int_\Omega \Bigl(\int_{\mathbb{R}^3} \chi_\varepsilon(x - Q_{2,t}(a))^2\,dx\Bigr)\|P_{1,t}(a) - P_{2,t}(a)\|^2\,d\mu(a) = K_\varepsilon^2 \|\Delta P_t\|_{L^2(\mu)}^2.$$
The triangle inequality $\|J_A + J_B\|_{L^2} \le \|J_A\|_{L^2} + \|J_B\|_{L^2}$ yields (2.9). $\square$

### Proof of Theorem 1

Fix $\delta > 0$ and define the smooth regularized Lyapunov functional on $[0, T]$:
$$\mathcal{D}_\delta(\tau) := w_{\varepsilon, M}\sqrt{\|\Delta Q_\tau\|_{L^2(\mu)}^2 + \delta^2} + \sqrt{\|\Delta P_\tau\|_{L^2(\mu)}^2 + \delta^2} + \sqrt{\|\Delta E_\tau\|_{L^2(\mathbb{R}^3)}^2 + \|\Delta B_\tau\|_{L^2(\mathbb{R}^3)}^2 + \delta^2}. \tag{2.10}$$
In any real Hilbert space $\mathcal{H}$, if $u : [0, T] \to \mathcal{H}$ has strong derivative $u'(\tau)$ within $[0, T]$ at $\tau$, the bilinear inner-product rule gives $\frac{d}{d\tau}\|u(\tau)\|_{\mathcal{H}}^2 = 2\langle u(\tau), u'(\tau)\rangle_{\mathcal{H}}$, and since $\|u(\tau)\|_{\mathcal{H}}^2 + \delta^2 \ge \delta^2 > 0$, the chain rule gives
$$\frac{d}{d\tau}\sqrt{\|u(\tau)\|_{\mathcal{H}}^2 + \delta^2} = \frac{\langle u(\tau), u'(\tau)\rangle_{\mathcal{H}}}{\sqrt{\|u(\tau)\|_{\mathcal{H}}^2 + \delta^2}} \le \frac{\|u(\tau)\|_{\mathcal{H}}\,\|u'(\tau)\|_{\mathcal{H}}}{\sqrt{\|u(\tau)\|_{\mathcal{H}}^2 + \delta^2}} \le \|u'(\tau)\|_{\mathcal{H}}. \tag{2.11}$$
Applying (2.11) to the three terms of $\mathcal{D}_\delta(\tau)$ at any $\tau \in [0, T]$:

1. **Position term:** $\Delta Q'_\tau = v \circ P_{1,\tau} - v \circ P_{2,\tau}$ in $L^2(\mu)$, so by (2.11) and Lemma 2.1,
   $$w_{\varepsilon, M}\frac{d}{d\tau}\sqrt{\|\Delta Q_\tau\|_{L^2(\mu)}^2 + \delta^2} \le w_{\varepsilon, M}\|v \circ P_{1,\tau} - v \circ P_{2,\tau}\|_{L^2(\mu)} \le w_{\varepsilon, M}\|\Delta P_\tau\|_{L^2(\mu)}. \tag{2.12}$$
2. **Momentum term:** $\Delta P'_\tau = F_{1,\tau} - F_{2,\tau}$ in $L^2(\mu)$, so by (2.11) and Lemma 2.3(3),
   $$\frac{d}{d\tau}\sqrt{\|\Delta P_\tau\|_{L^2(\mu)}^2 + \delta^2} \le \sqrt{2}M S_\varepsilon \|\Delta Q_\tau\|_{L^2(\mu)} + K_\varepsilon M \|\Delta P_\tau\|_{L^2(\mu)} + \sqrt{2}K_\varepsilon \mathcal{F}_\tau. \tag{2.13}$$
3. **Electromagnetic field term:** By Faraday's law in `IsSolution`, $-\nabla \times E_{i,\tau} \in L^2(\mathbb{R}^3)$, hence $\nabla \times E_{i,\tau} \in L^2(\mathbb{R}^3)$. By Ampère's law in `IsSolution`, $\nabla \times B_{i,\tau} - J_\varepsilon[s_i](\tau) \in L^2(\mathbb{R}^3)$, and since $J_\varepsilon[s_i](\tau) \in L^2(\mathbb{R}^3)$ by Lemma 2.3(4), $\nabla \times B_{i,\tau} \in L^2(\mathbb{R}^3)$ as well. Furthermore, $E_{i,\tau}, B_{i,\tau} \in C^1(\mathbb{R}^3)$ gives linearity $\nabla \times \Delta E_\tau = \nabla \times E_{1,\tau} - \nabla \times E_{2,\tau} \in L^2(\mathbb{R}^3)$ and $\nabla \times \Delta B_\tau = \nabla \times B_{1,\tau} - \nabla \times B_{2,\tau} \in L^2(\mathbb{R}^3)$. Therefore Lemma 2.2 applies to $(\Delta E_\tau, \Delta B_\tau)$ and cancels the curl terms identically:
   $$\begin{aligned}
   \langle \Delta E_\tau, \Delta E'_\tau\rangle_{L^2} + \langle \Delta B_\tau, \Delta B'_\tau\rangle_{L^2}
   &= \langle \Delta E_\tau, \nabla \times \Delta B_\tau\rangle_{L^2} - \langle \Delta E_\tau, J_\varepsilon[s_1](\tau) - J_\varepsilon[s_2](\tau)\rangle_{L^2} - \langle \Delta B_\tau, \nabla \times \Delta E_\tau\rangle_{L^2} \\
   &= -\langle \Delta E_\tau, J_\varepsilon[s_1](\tau) - J_\varepsilon[s_2](\tau)\rangle_{L^2} \le \|\Delta E_\tau\|_{L^2}\,\bigl\|J_\varepsilon[s_1](\tau) - J_\varepsilon[s_2](\tau)\bigr\|_{L^2}.
   \end{aligned}$$
   Dividing by $\sqrt{\mathcal{F}_\tau^2 + \delta^2} \ge \|\Delta E_\tau\|_{L^2}$ and substituting Lemma 2.3(4) gives
   $$\frac{d}{d\tau}\sqrt{\mathcal{F}_\tau^2 + \delta^2} \le S_\varepsilon \|\Delta Q_\tau\|_{L^2(\mu)} + K_\varepsilon \|\Delta P_\tau\|_{L^2(\mu)}. \tag{2.14}$$

Summing (2.12)–(2.14) and using $w_{\varepsilon, M}^2 = (1 + \sqrt{2}M)S_\varepsilon$ (since $(1 + \sqrt{2}M)S_\varepsilon \ge 0$), we obtain
$$\begin{aligned}
\mathcal{D}'_\delta(\tau)
&\le (1 + \sqrt{2}M)S_\varepsilon \|\Delta Q_\tau\|_{L^2(\mu)} + \bigl(w_{\varepsilon, M} + K_\varepsilon(1 + M)\bigr)\|\Delta P_\tau\|_{L^2(\mu)} + \sqrt{2}K_\varepsilon \mathcal{F}_\tau \\
&= w_{\varepsilon, M}\bigl(w_{\varepsilon, M}\|\Delta Q_\tau\|_{L^2(\mu)}\bigr) + \bigl(w_{\varepsilon, M} + K_\varepsilon(1 + M)\bigr)\|\Delta P_\tau\|_{L^2(\mu)} + \sqrt{2}K_\varepsilon \mathcal{F}_\tau \\
&\le \Gamma_{\varepsilon, M}\Bigl(w_{\varepsilon, M}\|\Delta Q_\tau\|_{L^2(\mu)} + \|\Delta P_\tau\|_{L^2(\mu)} + \mathcal{F}_\tau\Bigr) \le \Gamma_{\varepsilon, M}\mathcal{D}_\delta(\tau),
\end{aligned} \tag{2.15}$$
because $0 \le w_{\varepsilon, M} \le w_{\varepsilon, M} + K_\varepsilon(1 + M) \le \Gamma_{\varepsilon, M}$ and $\sqrt{2}K_\varepsilon \le \Gamma_{\varepsilon, M}$. Consequently, the auxiliary function $g(\tau) := e^{-\Gamma_{\varepsilon, M}\tau}\mathcal{D}_\delta(\tau)$ has nonpositive derivative on $[0, T]$, so for every $t \in [0, T]$,
$$\mathcal{D}_{\varepsilon, M}(s_1, s_2; t) \le \mathcal{D}_\delta(t) \le e^{\Gamma_{\varepsilon, M} t}\mathcal{D}_\delta(0) \le e^{\Gamma_{\varepsilon, M} t}\bigl(\mathcal{D}_{\varepsilon, M}(s_1, s_2; 0) + (w_{\varepsilon, M} + 2)\delta\bigr),$$
using $\sqrt{a^2 + \delta^2} \le a + \delta$ for $a, \delta \ge 0$. Since $\delta > 0$ is arbitrary, sending $\delta \downarrow 0$ yields (1.6). $\square$

---

## 3. Proof of Theorem 2 (Sharp $O(\varepsilon^2)$ Regularization Bias to Classical Relativistic Vlasov–Maxwell)

We now prove Theorem 2, quantifying the exact $O(\varepsilon^2)$ convergence of the regularized Vlasov–Maxwell PDE (1.5) to the unregularized classical relativistic Vlasov–Maxwell system and proving sharpness of the $O(\varepsilon^2)$ exponent.

### Lemma 3.1 (Exact Momentum Divergence-Freeness and Radial Second-Order Convolution Remainder)

1. **Momentum divergence-freeness of the Lorentz force:** For every vector $B \in \mathbb{R}^3$ and every $\xi \in \mathbb{R}^3$,
   $$\nabla_\xi \cdot \bigl(v(\xi) \times B\bigr) = 0. \tag{3.1}$$
   Consequently, for any spatially dependent fields $(\mathcal{E}(t, x), \mathcal{B}(t, x))$, the relativistic Vlasov vector field $\mathcal{V}(t, x, \xi) := \bigl(v(\xi),\, \mathcal{E}(t, x) + v(\xi) \times \mathcal{B}(t, x)\bigr)$ is divergence-free on $\mathbb{R}^6_{x, \xi}$, its flow preserves Lebesgue measure $dx\,d\xi$, and $\int_{\mathbb{R}^6} \varphi\,\mathcal{V}\cdot\nabla_{x,\xi}\varphi\,dx\,d\xi = 0$ for every $\varphi \in H^1(\mathbb{R}^6)$ with bounded $\mathcal{V}$.
2. **Exact $O(\varepsilon^2)$ convolution remainder:** Let $\chi_\varepsilon(y) = \varepsilon^{-3}\chi(y/\varepsilon)$ for any radially symmetric non-negative unit-mass profile $\chi$ supported in $\overline{B(0, 1)}$ with $c_2 := \int_{\mathbb{R}^3} |z|^2\chi(z)\,dz$ ($c_2 = \frac{1}{3}$ for the quartic profile (1.2)). Then for every $k \in \mathbb{N}_0$ and every $g \in H^{k+2}(\mathbb{R}^3)$ (respectively $g \in C^{k+2}_b(\mathbb{R}^3)$),
   $$\|\chi_\varepsilon * g - g\|_{H^k(\mathbb{R}^3)} \le \frac{c_2}{2}\varepsilon^2 \|D^2 g\|_{H^k(\mathbb{R}^3)}, \qquad \|\chi_\varepsilon * g - g\|_{C^k_b(\mathbb{R}^3)} \le \frac{c_2}{2}\varepsilon^2 \|D^2 g\|_{C^k_b(\mathbb{R}^3)}. \tag{3.2}$$

#### Proof

**(1)** Differentiating $v_k(\xi) = (1 + |\xi|^2)^{-1/2}\xi_k$ with respect to $\xi_j$ gives
$$\frac{\partial v_k}{\partial \xi_j}(\xi) = (1 + |\xi|^2)^{-1/2}\delta_{jk} - (1 + |\xi|^2)^{-3/2}\xi_j\xi_k = \frac{\partial v_j}{\partial \xi_k}(\xi). \tag{3.3}$$
Contracting this symmetric tensor with the totally antisymmetric Levi-Civita symbol $\varepsilon_{jkl}$ yields
$$\nabla_\xi \cdot \bigl(v(\xi) \times B\bigr) = \sum_{j,k,l=1}^3 \varepsilon_{jkl}\,\frac{\partial v_k}{\partial \xi_j}(\xi)\,B_l = 0.$$
Since $\nabla_x \cdot v(\xi) = 0$ and $\nabla_\xi \cdot \mathcal{E}(t, x) = 0$, $\nabla_{x,\xi}\cdot\mathcal{V} = 0$ identically.

**(2)** Since $\chi$ is radial, $\int_{\mathbb{R}^3} \chi(z)\,dz = 1$ and $\int_{\mathbb{R}^3} z\,\chi(z)\,dz = 0$ by oddness $z \mapsto -z$. For smooth $g$ (and for general $g \in H^{k+2}$ by density of $\mathcal{S}(\mathbb{R}^3)$), Taylor expansion with integral remainder around $x$ gives
$$(\chi_\varepsilon * g)(x) - g(x) = \int_{\mathbb{R}^3} \chi(z)\bigl(g(x - \varepsilon z) - g(x) + \varepsilon Dg(x)z\bigr)\,dz = \varepsilon^2 \int_{\mathbb{R}^3} \chi(z)\int_0^1 (1 - \theta)\,\langle D^2 g(x - \theta\varepsilon z) z, z\rangle\,d\theta\,dz.$$
Differentiating $\partial_x^\alpha$ for $|\alpha| \le k$ commutes with convolution and shifting, and applying Minkowski's integral inequality in $L^2(\mathbb{R}^3)$ (or $L^\infty(\mathbb{R}^3)$) together with translation invariance $\|D^2\partial_x^\alpha g(\cdot - \theta\varepsilon z)\|_{L^2} = \|D^2\partial_x^\alpha g\|_{L^2}$ yields
$$\|\partial_x^\alpha(\chi_\varepsilon * g - g)\|_{L^2} \le \varepsilon^2 \int_{\mathbb{R}^3} \chi(z)|z|^2 \Bigl(\int_0^1 (1 - \theta)\,d\theta\Bigr)\|D^2\partial_x^\alpha g\|_{L^2}\,dz = \frac{c_2}{2}\varepsilon^2 \|D^2\partial_x^\alpha g\|_{L^2},$$
and identically in $L^\infty$. Summing over $|\alpha| \le k$ proves (3.2). $\square$

### Proof of Theorem 2

Let $(f, E, B) \in C([0, T]; H^5(\mathbb{R}^6) \times H^5(\mathbb{R}^3)^2)$ be the unregularized classical solution on $[0, T]$ with $\operatorname{supp} f_0 \subset B(0, R_0) \times B(0, P_0)$, and set $M_5 := \sup_{t \in [0, T]}\bigl(\|f(t)\|_{H^5(\mathbb{R}^6)} + \|E(t)\|_{H^5(\mathbb{R}^3)} + \|B(t)\|_{H^5(\mathbb{R}^3)}\bigr) < \infty$. By finite propagation speed $|v(\xi)| < 1$ and boundedness of $\|E\|_{L^\infty} + \|B\|_{L^\infty} \le C_{\mathrm{Sob}} M_5$ via the Sobolev embedding $H^2(\mathbb{R}^3) \hookrightarrow L^\infty(\mathbb{R}^3)$, $\operatorname{supp}_\xi f(t) \subset \overline{B(0, P_1)}$ for all $t \in [0, T]$, where $P_1 := P_0 + C_{\mathrm{Sob}} M_5 T$.

For each fixed $\varepsilon \in (0, 1]$, the regularized system (1.5) with smooth initial data $(f^\varepsilon(0), E^\varepsilon(0), B^\varepsilon(0)) = (f_0, \chi_\varepsilon * E_0, B_0) \in H^5$ satisfies the Gauss constraints $\nabla \cdot E^\varepsilon(0) = \chi_\varepsilon * (\nabla \cdot E_0) = \chi_\varepsilon * \rho[f_0]$ and $\nabla \cdot B^\varepsilon(0) = 0$. Moreover, because the Lorentz force in (1.5) is smoothed by $\chi_\varepsilon$, the Glassey–Strauss continuation criterion (Glassey and Strauss, 1986; Bouchut, Golse, and Pallard, 2003; Golse, 2012) guarantees a unique maximal classical $H^5$ solution $(f^\varepsilon, E^\varepsilon, B^\varepsilon)$ — in fact global in time because $\|\chi_\varepsilon * E^\varepsilon(t)\|_{L^\infty} \le K_\varepsilon \|E^\varepsilon(t)\|_{L^2}$ is controlled by total energy conservation, though we need **$\varepsilon$-uniform** $H^3$ bounds independent of $K_\varepsilon \sim \varepsilon^{-3/2}$.

**Step 1 ($\varepsilon$-uniform $H^3$ difference bootstrap).** Set $\delta f := f^\varepsilon - f$, $\delta E := E^\varepsilon - E$, $\delta B := B^\varepsilon - B$, and define the combined $H^3$ error norm
$$\mathcal{N}_3(t) := \Bigl(\|\delta f(t)\|_{H^3(\mathbb{R}^6)}^2 + \|\delta E(t)\|_{H^3(\mathbb{R}^3)}^2 + \|\delta B(t)\|_{H^3(\mathbb{R}^3)}^2\Bigr)^{1/2}. \tag{3.4}$$
At $t = 0$, $\delta f(0) = 0$, $\delta B(0) = 0$, and $\|\delta E(0)\|_{H^3} = \|\chi_\varepsilon * E_0 - E_0\|_{H^3} \le \frac{\varepsilon^2}{6}\|D^2 E_0\|_{H^3} \le \frac{M_5}{6}\varepsilon^2$ by Lemma 3.1(2). Let $\varepsilon_1 := \min\bigl(1, (3/M_5)^{1/2}\bigr)$ so $\mathcal{N}_3(0) \le \frac{1}{2}$ for $\varepsilon \le \varepsilon_1$, and define the bootstrap horizon
$$T_\varepsilon := \sup\bigl\{\tau \in [0, T] : \sup_{0 \le s \le \tau} \mathcal{N}_3(s) \le 1\bigr\} \in (0, T]. \tag{3.5}$$
For all $t \in [0, T_\varepsilon]$, Sobolev embedding $H^2(\mathbb{R}^3) \hookrightarrow L^\infty(\mathbb{R}^3)$ and Young's inequality $\|\chi_\varepsilon\|_{L^1} = 1$ imply
$$\|\chi_\varepsilon * E^\varepsilon(t)\|_{W^{1,\infty}} + \|\chi_\varepsilon * B^\varepsilon(t)\|_{W^{1,\infty}} \le \|E^\varepsilon(t)\|_{W^{1,\infty}} + \|B^\varepsilon(t)\|_{W^{1,\infty}} \le C_{\mathrm{Sob}}(M_5 + 2). \tag{3.6}$$
Integrating $|\dot{\Xi}^\varepsilon(t)| \le \|\chi_\varepsilon * E^\varepsilon(t)\|_{L^\infty} + \|\chi_\varepsilon * B^\varepsilon(t)\|_{L^\infty}$ along characteristics shows that **both** $f(t)$ and $f^\varepsilon(t)$ have momentum support uniformly contained in the $\varepsilon$-independent ball
$$\operatorname{supp}_\xi f(t) \cup \operatorname{supp}_\xi f^\varepsilon(t) \subset \overline{B(0, P_*)}, \qquad P_* := P_0 + C_{\mathrm{Sob}}(M_5 + 2)T, \quad \forall t \in [0, T_\varepsilon]. \tag{3.7}$$

**Step 2 ($H^3$ energy estimate without $\varepsilon^{-1}$ loss).** Set $F^\varepsilon := (\chi_\varepsilon * E^\varepsilon) + v(\xi) \times (\chi_\varepsilon * B^\varepsilon)$ and $F := E + v(\xi) \times B$. Subtracting the unregularized Vlasov–Maxwell equations from (1.5) gives
$$\begin{aligned}
\bigl(\partial_t + v(\xi)\cdot\nabla_x + F^\varepsilon \cdot \nabla_\xi\bigr)\,\delta f &= -(F^\varepsilon - F)\cdot\nabla_\xi f, \\
\partial_t \delta E &= \nabla_x \times \delta B - \chi_\varepsilon * j[\delta f] - \bigl(\chi_\varepsilon * j[f] - j[f]\bigr), \\
\partial_t \delta B &= -\nabla_x \times \delta E,
\end{aligned} \tag{3.8}$$
where we decompose the Lorentz-force discrepancy into dynamic difference plus $O(\varepsilon^2)$ regularization defect:
$$F^\varepsilon - F = (\chi_\varepsilon * \delta E) + v(\xi)\times(\chi_\varepsilon * \delta B) + R_E^\varepsilon + v(\xi)\times R_B^\varepsilon, \qquad R_E^\varepsilon := \chi_\varepsilon * E - E, \quad R_B^\varepsilon := \chi_\varepsilon * B - B. \tag{3.9}$$
Similarly, set $R_j^\varepsilon := \chi_\varepsilon * j[f] - j[f]$. By Lemma 3.1(2) and compact $\xi$-support (3.7) (which gives $\|j[f](t)\|_{H^5(\mathbb{R}^3)} \le |B(0, P_*)|^{1/2}\|f(t)\|_{H^5(\mathbb{R}^6)}$ by Cauchy–Schwarz in $\xi$), we have for all $t \in [0, T]$:
$$\|R_E^\varepsilon(t)\|_{H^3(\mathbb{R}^3)} + \|R_B^\varepsilon(t)\|_{H^3(\mathbb{R}^3)} + \|R_j^\varepsilon(t)\|_{H^3(\mathbb{R}^3)} \le C_1(P_*, M_5)\,\varepsilon^2. \tag{3.10}$$

Now apply $\partial_x^\alpha \partial_\xi^\beta$ ($|\alpha| + |\beta| \le 3$) to the first equation of (3.8) and $\partial_x^\gamma$ ($|\gamma| \le 3$) to the Maxwell equations in (3.8):
- In the Maxwell sector, testing $(\partial_x^\gamma \delta E, \partial_x^\gamma \delta B)$ in $L^2(\mathbb{R}^3)$ cancels the curl pair $\langle \partial_x^\gamma \delta E, \nabla \times \partial_x^\gamma \delta B\rangle_{L^2} - \langle \partial_x^\gamma \delta B, \nabla \times \partial_x^\gamma \delta E\rangle_{L^2} = 0$ by Lemma 2.2. Using $\|\chi_\varepsilon * \partial_x^\gamma j[\delta f]\|_{L^2} \le \|\partial_x^\gamma j[\delta f]\|_{L^2}$ (since $\|\chi_\varepsilon\|_{L^1} = 1$) and $\|\partial_x^\gamma j[\delta f]\|_{L^2(\mathbb{R}^3)} \le |B(0, P_*)|^{1/2}\|\partial_x^\gamma \delta f\|_{L^2(\mathbb{R}^6)}$ (by (3.7) and Cauchy–Schwarz on $B(0, P_*)$) gives
  $$\frac{1}{2}\frac{d}{dt}\Bigl(\|\delta E\|_{H^3}^2 + \|\delta B\|_{H^3}^2\Bigr) \le C_2(P_*)\,\|\delta E\|_{H^3}\bigl(\|\delta f\|_{H^3} + C_1\varepsilon^2\bigr). \tag{3.11}$$
- In the Vlasov sector, applying $\partial_x^\alpha\partial_\xi^\beta$ ($|\alpha| + |\beta| \le 3$) yields
  $$\bigl(\partial_t + v(\xi)\cdot\nabla_x + F^\varepsilon \cdot \nabla_\xi\bigr)\bigl(\partial_x^\alpha\partial_\xi^\beta \delta f\bigr) = -\bigl[\partial_x^\alpha\partial_\xi^\beta,\, v(\xi)\cdot\nabla_x + F^\varepsilon \cdot \nabla_\xi\bigr]\delta f - \partial_x^\alpha\partial_\xi^\beta\bigl((F^\varepsilon - F)\cdot\nabla_\xi f\bigr).$$
  By Lemma 3.1(1), testing the left-hand side against $\partial_x^\alpha\partial_\xi^\beta \delta f$ in $L^2(\mathbb{R}^6)$ gives $\frac{1}{2}\frac{d}{dt}\|\partial_x^\alpha\partial_\xi^\beta \delta f\|_{L^2(\mathbb{R}^6)}^2$.
  - In the commutator $[\partial_x^\alpha\partial_\xi^\beta,\, v(\xi)\cdot\nabla_x + F^\varepsilon\cdot\nabla_\xi]\delta f$, every term has derivatives on $\delta f$ of total order at most $3$ (since at least one derivative hits $v(\xi)$ or $F^\varepsilon$). All derivatives of $v(\xi)$ up to order $3$ are uniformly bounded on $\mathbb{R}^3$; for $F^\varepsilon = \chi_\varepsilon * (E + \delta E) + v(\xi)\times\chi_\varepsilon * (B + \delta B)$, if $1$ spatial derivative hits $F^\varepsilon$ then $\|\nabla_x F^\varepsilon\|_{L^\infty} \le C_{\mathrm{Sob}}(M_5 + 2)$ by (3.6); if $2$ spatial derivatives hit $F^\varepsilon$ (leaving $2$ derivatives on $\delta f$), standard $L^4$–$L^4$ Hölder with $H^1(\mathbb{R}^3) \hookrightarrow L^4(\mathbb{R}^3)$ bounds $\|(\partial_x^2 F^\varepsilon)(\partial_{x,\xi}^2 \delta f)\|_{L^2(\mathbb{R}^6)} \le C\|F^\varepsilon\|_{H^3(\mathbb{R}^3)}\|\delta f\|_{H^3(\mathbb{R}^6)} \le C(M_5 + 1)\|\delta f\|_{H^3}$; and if all $3$ spatial derivatives hit $F^\varepsilon$ (leaving $1$ $\xi$-derivative on $\delta f$), $L^2_x$–$L^\infty_x$ Hölder with $H^2_x \hookrightarrow L^\infty_x$ gives $\|(\partial_x^3 F^\varepsilon)(\nabla_\xi \delta f)\|_{L^2(\mathbb{R}^6)} \le C\|\partial_x^3 F^\varepsilon\|_{L^2_x}\|\nabla_\xi \delta f\|_{H^2_x L^2_\xi} \le C(M_5 + 1)\|\delta f\|_{H^3(\mathbb{R}^6)}$. Crucially, because $\|\chi_\varepsilon * g\|_{H^s} \le \|g\|_{H^s}$, **not a single negative power of $\varepsilon$ ever enters**.
  - In the source term $\partial_x^\alpha\partial_\xi^\beta\bigl((F^\varepsilon - F)\cdot\nabla_\xi f\bigr)$, $\nabla_\xi f(t) \in H^4(\mathbb{R}^6)$ has compact $\xi$-support in $B(0, P_*)$, so Sobolev product bounds and $\|\chi_\varepsilon * \delta E\|_{H^3} \le \|\delta E\|_{H^3}$ together with (3.10) yield
    $$\bigl\|\partial_x^\alpha\partial_\xi^\beta\bigl((F^\varepsilon - F)\cdot\nabla_\xi f\bigr)\bigr\|_{L^2(\mathbb{R}^6)} \le C_3(P_*, M_5)\bigl(\|\delta E\|_{H^3} + \|\delta B\|_{H^3} + \varepsilon^2\bigr).$$

Combining the Vlasov and Maxwell bounds over all $|\alpha| + |\beta| \le 3$ and $|\gamma| \le 3$ yields a constant $C_4 = C_4(P_*, M_5) > 0$ independent of $\varepsilon$ such that on $[0, T_\varepsilon]$,
$$\frac{d}{dt}\mathcal{N}_3(t) \le C_4\bigl(\mathcal{N}_3(t) + \varepsilon^2\bigr), \qquad \mathcal{N}_3(0) \le \frac{M_5}{6}\varepsilon^2.$$
By Grönwall's inequality, for all $t \in [0, T_\varepsilon]$,
$$\mathcal{N}_3(t) \le e^{C_4 T}\Bigl(\frac{M_5}{6} + C_4 T\Bigr)\varepsilon^2 =: C_* \varepsilon^2. \tag{3.12}$$
Choose $\varepsilon_0 := \min\bigl(\varepsilon_1, (2 C_*)^{-1/2}\bigr) > 0$. For every $\varepsilon \in (0, \varepsilon_0]$, (3.12) implies $\sup_{0 \le t \le T_\varepsilon}\mathcal{N}_3(t) \le \frac{1}{2} < 1$. By continuity of $t \mapsto \mathcal{N}_3(t)$ and maximality of $T_\varepsilon$ in (3.5), $T_\varepsilon = T$, proving (1.7).

**Step 3 (Uniform $W_p$ bound for all $p \in [1, \infty]$ via Monge characteristic coupling).** Let $\Phi_t^\varepsilon, \Phi_t : \mathbb{R}^6 \to \mathbb{R}^6$ be the characteristic flows of $(v(\xi), F^\varepsilon(t, x, \xi))$ and $(v(\xi), F(t, x, \xi))$ respectively from $t = 0$. By Lemma 3.1(1), both flows preserve Lebesgue measure on $\mathbb{R}^6$, so $f^\varepsilon(t)\,dx\,d\xi = (\Phi_t^\varepsilon)_\#(f_0\,dx\,d\xi)$ and $f(t)\,dx\,d\xi = (\Phi_t)_\#(f_0\,dx\,d\xi)$ as Borel probability measures. By (1.7), Sobolev embedding $H^2(\mathbb{R}^3) \hookrightarrow L^\infty(\mathbb{R}^3)$, and Lemma 3.1(2),
$$\sup_{t \in [0, T]}\|F^\varepsilon(t) - F(t)\|_{L^\infty(\mathbb{R}^6)} \le \sup_{t \in [0, T]}\Bigl(\|\delta E(t)\|_{L^\infty} + \|\delta B(t)\|_{L^\infty} + \|R_E^\varepsilon(t)\|_{L^\infty} + \|R_B^\varepsilon(t)\|_{L^\infty}\Bigr) \le C_5 \varepsilon^2.$$
Moreover, $\|D_{x,\xi} F(t)\|_{L^\infty(\mathbb{R}^6)} \le L_F < \infty$ uniformly on $[0, T]$. Along any initial point $z_0 = (x_0, \xi_0) \in \mathbb{R}^6$, writing $\Phi_t^\varepsilon(z_0) = (X_t^\varepsilon, \Xi_t^\varepsilon)$ and $\Phi_t(z_0) = (X_t, \Xi_t)$ gives
$$\frac{d}{dt}\bigl(|X_t^\varepsilon - X_t| + |\Xi_t^\varepsilon - \Xi_t|\bigr) \le |\Xi_t^\varepsilon - \Xi_t| + L_F\bigl(|X_t^\varepsilon - X_t| + |\Xi_t^\varepsilon - \Xi_t|\bigr) + C_5\varepsilon^2,$$
so Grönwall's inequality from $(X_0^\varepsilon, \Xi_0^\varepsilon) = (X_0, \Xi_0) = z_0$ gives $\sup_{z_0 \in \mathbb{R}^6}|\Phi_t^\varepsilon(z_0) - \Phi_t(z_0)| \le C_5 T e^{(1 + L_F)T}\varepsilon^2$. Under the deterministic coupling $(\Phi_t^\varepsilon, \Phi_t)_\#(f_0\,dx\,d\xi)$, we obtain for every $p \in [1, \infty)$,
$$W_p\bigl(f^\varepsilon(t), f(t)\bigr) \le W_\infty\bigl(f^\varepsilon(t), f(t)\bigr) \le \sup_{z_0 \in \operatorname{supp} f_0}\bigl|\Phi_t^\varepsilon(z_0) - \Phi_t(z_0)\bigr| \le C_5 T e^{(1 + L_F)T}\varepsilon^2,$$
proving (1.8).

**Step 4 (Sharpness of the exponent $2$).** Take any smooth initial datum with non-harmonic current $\Delta_x j[f_0](x_0) \neq 0$ (for example, $f_0(x, \xi) = \rho_0(x) g_0(\xi)$ with $\int v(\xi)g_0(\xi)\,d\xi = u_0 \neq 0$ and $\Delta\rho_0(x_0) \neq 0$). At $t = 0^+$, even if $E^\varepsilon(0) = E_0$ and $B^\varepsilon(0) = B_0$ are matched identically, Ampère's law gives
$$\partial_t\bigl(E^\varepsilon - E\bigr)(0, x_0) = -\bigl(\chi_\varepsilon * j[f_0] - j[f_0]\bigr)(x_0) = -\frac{c_2}{6}\varepsilon^2 \Delta_x j[f_0](x_0) + O(\varepsilon^4),$$
since $\int z_l z_m \chi(z)\,dz = \frac{c_2}{3}\delta_{lm}$ with $c_2 = \frac{1}{3} > 0$. By uniform $C^2_t$ boundedness of $\partial_t^2(E^\varepsilon - E)$ in $L^2$, $\|E^\varepsilon(t) - E(t)\|_{L^2} \ge c_0 t\,\varepsilon^2$ for small $t > 0$ and small $\varepsilon > 0$, proving that $O(\varepsilon^2)$ cannot be improved to $o(\varepsilon^2)$. $\square$

---

## 4. Proof of Theorem 3 (Combined Mean-Field and Vanishing-Cutoff Limit down to $\gamma < 1/3$ via Harmonic Spherical-Mean Wave Decomposition and 4D Spacetime-Grid Maxwell Bridge)

We now prove Theorem 3, establishing quantitative propagation of chaos for the microscopic $N$-particle relativistic Maxwell–Lorentz system (1.3) with vanishing charge radius $r_N = N^{-\gamma}$ across the entire sub-critical regime $\gamma \in (0, \frac{1}{3})$, and proving deterministic density blowup for $\gamma > \frac{1}{3}$.

Throughout this section, fix $\gamma \in (0, \frac{1}{3})$, set $r_N := N^{-\gamma}$ (for $N \ge 3$), and write $\chi^N := \chi_{r_N}$ for the rescaled quartic profile (1.2). By Theorem 2, for all $N \ge N_0$ (so $r_N \le \varepsilon_0$), the $r_N$-regularized Vlasov–Maxwell system (1.5) with initial data
$$f^N(0) = f_0, \qquad E^{\mu^N}(0) = E_0^b - \nabla_x\bigl(G * \chi^N * \rho[f_0]\bigr), \qquad B^{\mu^N}(0) = B_0^b \tag{4.1}$$
(since $-\nabla_x(G * \chi^N * \rho[f_0]) = \chi^N * (-\nabla_x(G * \rho[f_0]))$, the initial difference $E^{\mu^N}(0) - E(0) = \chi^N * E_0^{\mathrm{Coul}} - E_0^{\mathrm{Coul}}$ satisfies $\|E^{\mu^N}(0) - E(0)\|_{H^3} \le C r_N^2$) has a unique classical solution $(f^N, E^{\mu^N}, B^{\mu^N})$ on $[0, T]$ satisfying uniform $H^5$ bounds $\sup_{N \ge N_0}\sup_{t \in [0, T]}(\|f^N(t)\|_{H^5} + \|E^{\mu^N}(t)\|_{H^5} + \|B^{\mu^N}(t)\|_{H^5}) \le M_* < \infty$ (together with $\sup_{N \ge N_0}\sup_{t \in [0, T]}(\|\partial_t E^{\mu^N}(t)\|_{H^4} + \|\partial_t B^{\mu^N}(t)\|_{H^4}) \le C M_*$ from Maxwell's PDE) and
$$\sup_{t \in [0, T]} W_p\bigl(f^N(t), f(t)\bigr) \le C_0 r_N^2 = C_0 N^{-2\gamma} \qquad (\forall p \in [1, \infty]), \qquad \sup_{t \in [0, T]}\bigl(\|\chi^N * E^{\mu^N}(t) - E(t)\|_{L^\infty} + \|\chi^N * B^{\mu^N}(t) - B(t)\|_{L^\infty}\bigr) \le C_0 N^{-2\gamma}. \tag{4.2}$$
Since $|v(\xi)| < 1$ and $\operatorname{supp} f_0 \subset B(0, R_0) \times B(0, P_0)$, all mean-field and microscopic trajectories starting in $\operatorname{supp} f_0$ remain inside the spatial ball $B(0, \overline{r} - 1)$ for all $t \in [0, T]$, where $\overline{r} := R_0 + T + 3$, and all reference momenta satisfy $|\overline{P}(t; z_0)| \le P_*$ with strict subluminal speed bound $v_* := P_*(1 + P_*^2)^{-1/2} < 1$.

For initial $N$-tuple $Z_0 = (q_i^0, p_i^0)_{i=1}^N \sim f_0^{\otimes N}$:
- Let $Z(t) = \bigl(Q_i(t), P_i(t)\bigr)_{i=1}^N$ and $(E^N(t), B^N(t))$ be the microscopic solution of (1.3) with $\varepsilon = r_N$, initial particles $Z(0) = Z_0$, and initial fields $E^N(0) = E_0^b - \nabla_x(G * \chi^N * \rho[\mu_0^N[Z_0]])$, $B^N(0) = B_0^b$, where $\mu_t^N[Z_0] := \frac{1}{N}\sum_{i=1}^N \delta_{(Q_i(t), P_i(t))}$.
- Let $\overline{Z}(t) = \bigl(\overline{Q}_i(t), \overline{P}_i(t)\bigr)_{i=1}^N$ be $N$ **i.i.d. reference trajectories** starting from the same initial sample $\overline{Z}(0) = Z_0$ and driven by the deterministic regularized mean-field PDE fields $(\chi^N * E^{\mu^N}, \chi^N * B^{\mu^N})$:
  $$\frac{d}{dt}\overline{Q}_i(t) = v\bigl(\overline{P}_i(t)\bigr), \qquad \frac{d}{dt}\overline{P}_i(t) = (\chi^N * E^{\mu^N})\bigl(t, \overline{Q}_i(t)\bigr) + v\bigl(\overline{P}_i(t)\bigr) \times (\chi^N * B^{\mu^N})\bigl(t, \overline{Q}_i(t)\bigr). \tag{4.3}$$
  Because the flow of (4.3) pushes $f_0$ forward to $f^N(t)$, for every $t \in [0, T]$ the random variables $\bigl(\overline{Q}_i(t), \overline{P}_i(t)\bigr)_{i=1}^N$ are independent and identically distributed with law $f^N(t)$, and their spatial density $\rho[f^N(t)]$ satisfies $\sup_{N, t}\|\rho[f^N(t)]\|_{L^\infty(\mathbb{R}^3)} \le C_\rho < \infty$.

Following Lazarovici (`arXiv:1602.07251`, Section 7), define the logarithmically weighted trajectory deviation functional with $\lambda(N) := \sqrt{\log N}$:
$$J_t^N(Z_0) := \max\Bigl(N^{-1},\; \lambda(N)\max_{1 \le i \le N}\bigl|Q_i(t) - \overline{Q}_i(t)\bigr| + \max_{1 \le i \le N}\bigl|P_i(t) - \overline{P}_i(t)\bigr|\Bigr), \tag{4.4}$$
and introduce the stopping time at spatial scale $r_N$ (on $\{J_s^N \le r_N\}$ with $N \ge 3$, $\max_i |Q_i(s) - \overline{Q}_i(s)| \le \lambda(N)^{-1} r_N \le r_N$ and $\max_i |P_i(s)| \le P_* + r_N \le P_* + 1$, giving subluminal speed bound $v_*' := (P_* + 1)(1 + (P_* + 1)^2)^{-1/2} < 1$):
$$\tau_N(Z_0) := \inf\bigl\{t \in [0, T] : J_t^N(Z_0) > r_N\bigr\} \wedge T, \tag{4.5}$$
with the convention $\inf \varnothing = +\infty$ so $\tau_N = T$ whenever $\sup_{t \in [0, T]} J_t^N \le r_N$.

---

### Step 4.1: Exact Kirchhoff–Glassey–Strauss Wave Decomposition and Harmonic Spherical-Mean Shock Identity ($O(r_N^{-2})$ Supremum and $O(r_N^{-1})$ $L^2$-Variance)

In Lazarovici (`arXiv:1602.07251`, Theorem 5.3, Proposition 8.2, Remark 8.4, and Proposition 9.4), the cutoff restriction $\gamma < \frac{1}{12}$ arose from two sources: (i) bounding the homogeneous initial-field wave evolution $\partial_t Y(t) * E^N(0)$ via direct differentiation of $\chi^N * G$ at rate $O(t r_N^{-3})$ together with Hoeffding-type $L^\infty$ range bounds, and (ii) using auxiliary law-of-large-numbers events across spatial grids with second-derivative losses (Section 10, Lemma 10.2). We remove both bottlenecks by combining an exact harmonic spherical-mean identity for $E_0$, the complete Glassey–Strauss representation including the initial light-cone boundary terms $(E'_0, B'_0)$, a subluminal cone-crossing $O(r_N^{-1})$ $L^2$-variance bound, a two-level $4\mathrm{D}$ spacetime-grid Maxwell time-space Lipschitz bridge, and a purely deterministic trajectory-coupling proof under ball occupancy alone.

Let $Y(t)$ denote the $3\mathrm{D}$ Kirchhoff spherical-mean wave propagator on $\mathbb{R}^3$:
$$(Y(t) * g)(x) := \frac{t}{4\pi}\int_{\mathbb{S}^2} g(x - t\omega)\,d\sigma(\omega) \qquad (t > 0), \tag{4.6}$$
where $d\sigma$ is surface measure on $\mathbb{S}^2$ ($\sigma(\mathbb{S}^2) = 4\pi$; by symmetry $\omega \mapsto -\omega$, $x - t\omega$ and $x + t\omega$ define the same operator). Let $(E_{\mathrm{bg}}(t), B_{\mathrm{bg}}(t))$ be the smooth free Maxwell wave on $\mathbb{R}^3$ with divergence-free initial data $(E_0^b, B_0^b) \in H^5(\mathbb{R}^3)^2$ ($\partial_t E_{\mathrm{bg}}(0) = \nabla \times B_0^b$, $\partial_t B_{\mathrm{bg}}(0) = -\nabla \times E_0^b$). Notice that $(E_{\mathrm{bg}}, B_{\mathrm{bg}})$ is independent of $N$ and cancels identically in $(E^{\overline{Z}} - E^{\mu^N}, B^{\overline{Z}} - B^{\mu^N})$ and $(E^N - E^{\overline{Z}}, B^N - B^{\overline{Z}})$.

#### Lemma 4.1 (Exact Harmonic Spherical-Mean Representation of the Homogeneous Coulomb Wave Propagator)

Let $G(y) = \frac{1}{4\pi|y|}$ be the $3\mathrm{D}$ Newton–Coulomb kernel and $E_{\mathrm{Coul}}[\nu] := -\nabla_x(G * \chi^N * \nu)$ for any finite signed Borel measure $\nu$ on $\mathbb{R}^3$ of compact support. Then for every $t > 0$ and $x \in \mathbb{R}^3$:
1. **Exact spherical mean of $G$:**
   $$(Y(t) * G)(y) = \frac{t}{4\pi\max(|y|, t)}, \qquad \partial_t(Y(t) * G)(y) = \mathbf{1}_{\{|y| > t\}}\frac{1}{4\pi|y|}. \tag{4.7}$$
2. **Decomposition of homogeneous initial Coulomb field evolution into exterior Coulomb tail plus spherical-cap shell kernel:** Since convolution with $\chi^N * \nu$ commutes with $Y(t)$ and $-\nabla_x$,
   $$E_0[\nu](t, x) := \bigl(\partial_t Y(t) * E_{\mathrm{Coul}}[\nu]\bigr)(x) = \int_{\mathbb{R}^3} K_{\mathrm{hom}}^N(t, x - q)\,d\nu(q), \tag{4.8}$$
   where $K_{\mathrm{hom}}^N(t, z) := K_{\mathrm{ext}}^N(t, z) - K_{\mathrm{shell}}^N(t, z)$ splits into
   $$K_{\mathrm{ext}}^N(t, z) := \int_{|y| > t} \chi^N(z - y)\frac{y}{4\pi|y|^3}\,dy, \qquad K_{\mathrm{shell}}^N(t, z) := \frac{t}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - t\omega)\,\omega\,d\sigma(\omega). \tag{4.9}$$
3. **Optimal $O(r_N^{-2})$ supremum and $O(r_N^{-1})$ $L^2$-square-integral bounds (uniform in $t \in [0, T]$):** Let $S^N(t, z) := \frac{t}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - t\omega)\,d\sigma(\omega) \ge 0$ (so $|K_{\mathrm{shell}}^N(t, z)| \le S^N(t, z)$). There exists an absolute constant $C_{\mathrm{hom}} > 0$ such that for all $t > 0$ and all $r_N \in (0, 1]$,
   $$\sup_{z \in \mathbb{R}^3} \Bigl(\bigl|K_{\mathrm{hom}}^N(t, z)\bigr| + S^N(t, z)\Bigr) \le C_{\mathrm{hom}}\,r_N^{-2}, \qquad \int_{B(0, \overline{r} + R_0 + 1)} \Bigl(\bigl|K_{\mathrm{hom}}^N(t, z)\bigr|^2 + S^N(t, z)^2\Bigr)\,dz \le C_{\mathrm{hom}}(1 + \overline{r} + R_0)\,r_N^{-1}. \tag{4.10}$$

#### Proof of Lemma 4.1

**(1)** By Newton's shell theorem (harmonicity of $w \mapsto |w|^{-1}$ on $\mathbb{R}^3 \setminus \{0\}$), the spherical average of $(4\pi|y - t\omega|)^{-1}$ over $\omega \in \mathbb{S}^2$ equals $(4\pi|y|)^{-1}$ when $|y| > t$ and $(4\pi t)^{-1}$ when $|y| < t$, explicitly $\frac{1}{2}\int_{-1}^1 (|y|^2 + t^2 - 2|y|t u)^{-1/2}\,du = \frac{|y| + t - ||y| - t|}{2|y|t} = \frac{1}{\max(|y|, t)}$. Multiplying by $t$ gives $(Y(t)*G)(y) = \frac{t}{4\pi\max(|y|, t)}$, and differentiating in $t$ yields $\partial_t(Y(t)*G)(y) = \mathbf{1}_{\{|y| > t\}}\frac{1}{4\pi|y|}$.

**(2)** Convolving $\partial_t(Y(t)*G)$ with $\chi^N \in C^1_c(\mathbb{R}^3)$ defines $\Phi_t^N(z) := \int_{|y| > t} \chi^N(z - y)\frac{1}{4\pi|y|}\,dy$. Integrating $-\nabla_z \chi^N(z - y) = \nabla_y \chi^N(z - y)$ by parts on $\{|y| > t\}$ (whose boundary $\{|y| = t\}$ has outward unit normal $-\omega = -y/t$ from $\{|y| > t\}$, surface element $t^2\,d\sigma(\omega)$, and boundary weight $\frac{1}{4\pi t}\cdot t^2 = \frac{t}{4\pi}$) gives
$$-\nabla_z \Phi_t^N(z) = \int_{|y| > t} \chi^N(z - y)\frac{y}{4\pi|y|^3}\,dy - \frac{t}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - t\omega)\,\omega\,d\sigma(\omega) = K_{\mathrm{ext}}^N(t, z) - K_{\mathrm{shell}}^N(t, z),$$
and integrating against $\nu$ proves (4.8)–(4.9).

**(3)** Dropping $\mathbf{1}_{\{|y| > t\}}$ bounds $|K_{\mathrm{ext}}^N(t, z)| \le \int_{\mathbb{R}^3} \chi^N(z - y)(4\pi|y|^2)^{-1}\,dy$. If $|z| \ge 2 r_N$, then $|z - y| \le r_N \implies |y| \ge |z|/2$, so $|K_{\mathrm{ext}}^N(t, z)| \le (\pi |z|^2)^{-1}$; if $|z| < 2 r_N$, then $\chi^N(z - y) \le \|\chi\|_{L^\infty} r_N^{-3} \mathbf{1}_{\{|y| < 3 r_N\}}$, so $|K_{\mathrm{ext}}^N(t, z)| \le \|\chi\|_{L^\infty} r_N^{-3}\int_{|y| < 3 r_N} (4\pi|y|^2)^{-1}\,dy = 3\|\chi\|_{L^\infty} r_N^{-2}$. Hence $\sup_z |K_{\mathrm{ext}}^N(t, z)| \le C r_N^{-2}$ and
$$\int_{B(0, R_*)} |K_{\mathrm{ext}}^N(t, z)|^2\,dz \le \int_{|z| < 2 r_N} \bigl(3\|\chi\|_{L^\infty} r_N^{-2}\bigr)^2\,dz + \int_{2 r_N \le |z| \le R_*} \frac{dz}{\pi^2 |z|^4} \le C\,r_N^{-1}. \tag{4.11}$$

For the nonnegative spherical-cap kernel $S^N(t, z) \ge |K_{\mathrm{shell}}^N(t, z)|$, note that $\operatorname{supp}\chi^N = \overline{B(0, r_N)}$ implies $S^N(t, z) = 0$ unless $\bigl||z| - t\bigr| < r_N$.
- **Case A ($0 < t \le 2 r_N$):** Since $\chi^N \le \|\chi\|_{L^\infty} r_N^{-3}$ and $\sigma(\mathbb{S}^2) = 4\pi$, $S^N(t, z) \le t \|\chi\|_{L^\infty} r_N^{-3} \le 2\|\chi\|_{L^\infty} r_N^{-2}$ on $|z| \le t + r_N \le 3 r_N$ (volume $36\pi r_N^3$), giving $\int_{\mathbb{R}^3} S^N(t, z)^2\,dz \le 144\pi \|\chi\|_{L^\infty}^2 r_N^{-1}$.
- **Case B ($t > 2 r_N$):** Here $S^N(t, z)$ is supported in the spherical shell $t - r_N < |z| < t + r_N$ (so $|z| > t/2 > r_N$). Writing $\cos\theta = \frac{z}{|z|}\cdot\omega$, $|z - t\omega|^2 = (|z| - t)^2 + 2|z|t(1 - \cos\theta) \le r_N^2$ forces $1 - \cos\theta \le \frac{r_N^2}{2|z|t} \le \frac{r_N^2}{t^2}$, restricting $\omega \in \mathbb{S}^2$ to a spherical cap of surface area at most $2\pi r_N^2 / t^2$. Therefore
  $$S^N(t, z) \le \frac{t}{4\pi} \cdot \Bigl(2\pi\frac{r_N^2}{t^2}\Bigr)\cdot \|\chi\|_{L^\infty} r_N^{-3} = \frac{\|\chi\|_{L^\infty}}{2\,t\,r_N} \le \frac{\|\chi\|_{L^\infty}}{4}\,r_N^{-2}. \tag{4.12}$$
  Since the shell $t - r_N < |z| < t + r_N$ has $3\mathrm{D}$ volume $\frac{4\pi}{3}\bigl((t + r_N)^3 - (t - r_N)^3\bigr) \le 12\pi t^2 r_N$, integrating the square of (4.12) cancels $t^2$:
  $$\int_{\mathbb{R}^3} S^N(t, z)^2\,dz \le (12\pi t^2 r_N)\cdot \Bigl(\frac{\|\chi\|_{L^\infty}}{2\,t\,r_N}\Bigr)^2 = 3\pi\|\chi\|_{L^\infty}^2\,r_N^{-1}. \tag{4.13}$$
Combining (4.11)–(4.13) establishes (4.10). $\square$

---

#### Lemma 4.2 (Exact Glassey–Strauss Field Representation Including Initial Light-Cone Boundary Terms)

Let $\nu_t$ ($t \in [0, T]$) be the measure-valued characteristic flow of any solution of (1.3) at cutoff $\varepsilon = r_N$ (specifically $\nu_t = \mu_t^N[Z_0]$, $\nu_t = \overline{\mu}_t^N[Z_0]$ driven by a given smooth force $\mathcal{F}(s, q, p)$, or $\nu_t = f^N(t)\,dq\,dp$), with initial electromagnetic fields $E(0) = E_0^b + E_{\mathrm{Coul}}[\rho[\nu_0]]$ and $B(0) = B_0^b$. Following Bouchut, Golse, and Pallard (2003, Lemma 3.1) and Lazarovici (`arXiv:1602.07251`, Section 2.1), the electromagnetic fields admit the exact decomposition
$$\begin{aligned}
E(t, x) &= E_{\mathrm{bg}}(t, x) + E_0[\rho[\nu_0]](t, x) + E'_0[\nu_0](t, x) + E_1[\nu](t, x) + E_2[\nu](t, x), \\
B(t, x) &= B_{\mathrm{bg}}(t, x) + B'_0[\nu_0](t, x) + B_1[\nu](t, x) + B_2[\nu](t, x),
\end{aligned} \tag{4.14}$$
where $E_0[\rho[\nu_0]]$ is given by (4.8)–(4.9) and the remaining three source components are:
1. **Glassey–Strauss initial light-cone boundary terms (`|y| = t`, $s = 0$):**
   $$E'_0[\nu_0](t, x) := \int_{\mathbb{R}^6} K_{E, \mathrm{bdry}}^N(t, x - q, p)\,d\nu_0(q, p), \qquad B'_0[\nu_0](t, x) := \int_{\mathbb{R}^6} K_{B, \mathrm{bdry}}^N(t, x - q, p)\,d\nu_0(q, p),$$
   $$K_{E, \mathrm{bdry}}^N(t, z, p) := \frac{t}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - t\omega)\,\frac{\omega - v(p)}{1 - v(p)\cdot\omega}\,d\sigma(\omega), \qquad K_{B, \mathrm{bdry}}^N(t, z, p) := \frac{t}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - t\omega)\,\frac{\omega \times (\omega - v(p))}{1 - v(p)\cdot\omega}\,d\sigma(\omega). \tag{4.15}$$
2. **Retarded velocity (relativistic Coulomb) terms ($\tau^0 = 1$ in $(\tau, \omega)$, i.e. $|y|^{-2}$ in $y = \tau\omega$):**
   $$E_1[\nu](t, x) := \int_0^t \int_{\mathbb{R}^6} K_E^{1, N}(t - s, x - q, p)\,d\nu_s(q, p)\,ds, \qquad B_1[\nu](t, x) := \int_0^t \int_{\mathbb{R}^6} K_B^{1, N}(t - s, x - q, p)\,d\nu_s(q, p)\,ds,$$
   $$K_E^{1, N}(\tau, z, p) := \frac{1}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - \tau\omega)\,\mathbf{a}_{E, 1}(\omega, p)\,d\sigma(\omega), \qquad \mathbf{a}_{E, 1}(\omega, p) := \frac{(1 - |v(p)|^2)(\omega - v(p))}{(1 - v(p)\cdot\omega)^2}, \tag{4.16}$$
   and $K_B^{1, N}(\tau, z, p) := \frac{1}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - \tau\omega)\,\mathbf{a}_{B, 1}(\omega, p)\,d\sigma(\omega)$ with $\mathbf{a}_{B, 1}(\omega, p) := \omega \times \mathbf{a}_{E, 1}(\omega, p)$.
3. **Retarded acceleration (radiation) terms ($\tau^1 = \tau$ in $(\tau, \omega)$, i.e. $|y|^{-1}$ in $y = \tau\omega$):**
   $$E_2[\nu](t, x) := \int_0^t \int_{\mathbb{R}^6} K_E^{2, N}(t - s, x - q, p)\bigl[\mathcal{F}(s, q, p)\bigr]\,d\nu_s(q, p)\,ds, \quad B_2[\nu](t, x) := \int_0^t \int_{\mathbb{R}^6} K_B^{2, N}(t - s, x - q, p)\bigl[\mathcal{F}(s, q, p)\bigr]\,d\nu_s(q, p)\,ds,$$
   $$K_E^{2, N}(\tau, z, p)[F] := \frac{\tau}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - \tau\omega)\,\mathbf{a}_{E, 2}(\omega, p)[F]\,d\sigma(\omega), \qquad \mathbf{a}_{E, 2}(\omega, p)[F] := \frac{\omega \times \bigl((\omega - v(p)) \times (D_p v(p)F)\bigr)}{(1 - v(p)\cdot\omega)^2}, \tag{4.17}$$
   and $K_B^{2, N}(\tau, z, p)[F] := \frac{\tau}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - \tau\omega)\,\mathbf{a}_{B, 2}(\omega, p)[F]\,d\sigma(\omega)$ with $\mathbf{a}_{B, 2}(\omega, p)[F] := \omega \times \mathbf{a}_{E, 2}(\omega, p)[F]$, where $\mathcal{F}(s, Q(s), P(s)) = \dot{P}(s)$ is the acting regularized Lorentz force.

#### Proof of Lemma 4.2 (and Exact Single-Static-Charge Verification)

Subtracting $(E_{\mathrm{bg}}, B_{\mathrm{bg}})$, the source-induced field $(\widetilde{E}, \widetilde{B}) := (E - E_{\mathrm{bg}}, B - B_{\mathrm{bg}})$ solves $\Box\widetilde{E} = -\nabla_x \rho^N - \partial_t J^N$ with $\widetilde{E}(0) = E_{\mathrm{Coul}}[\rho[\nu_0]]$, $\partial_t\widetilde{E}(0) = -J^N(0)$, and $\Box\widetilde{B} = \nabla_x \times J^N$ with $\widetilde{B}(0) = \partial_t\widetilde{B}(0) = 0$. By linearity over the characteristic measure $\nu_0$, consider a single smooth subluminal trajectory $(Q(s), P(s))$ starting at $(q_0, p_0)$ with $v_r(y) := v(P(t - |y|))$, $\dot{v}_r(y) := \frac{d}{ds}v(P(s))|_{s = t - |y|} = D_p v(P(t - |y|))\mathcal{F}(t - |y|, Q(t - |y|), P(t - |y|))$, and $w(y) := x - y - Q(t - |y|)$ on $B(0, t) \setminus \{0\}$ ($\omega := y/|y|$, $\tau := |y|$). Because $\partial_{y_j}[\chi^N(w(y))] = -\partial_j\chi^N(w(y)) + (\nabla\chi^N(w(y))\cdot v_r(y))\omega_j$, solving for $\nabla\chi^N(w(y))\cdot v_r(y) = (1 - v_r(y)\cdot\omega)^{-1} v_r(y)\cdot\nabla_y[\chi^N(w(y))]$ yields the pointwise chain-rule identity
$$-\partial_{x_k}\chi^N\bigl(x - y - Q(s)\bigr) - \partial_s\Bigl[\chi^N\bigl(x - y - Q(s)\bigr) v_k(P(s))\Bigr]\Big|_{s = t - |y|} = \sum_{j=1}^3 \Bigl(\delta_{jk} + \frac{(\omega_k - v_{r, k})v_{r, j}}{1 - v_r\cdot\omega}\Bigr)\partial_{y_j}\bigl[\chi^N(w(y))\bigr] - \chi^N(w(y))\,\dot{v}_{r, k}(y).$$
Multiplying by $(4\pi|y|)^{-1}$ and applying Gauss–Green integration by parts on $\{|y| < t\}$:
- The outer boundary $\{|y| = t\}$ ($s = 0$, outward normal $+\omega$, surface element $t^2\,d\sigma(\omega)$, multiplied by $(4\pi t)^{-1}$) contributes $\frac{t}{4\pi}\int_{\mathbb{S}^2} \chi^N(x - q_0 - t\omega)\frac{\omega - (v(p_0)\cdot\omega)v(p_0)}{1 - v(p_0)\cdot\omega}\,d\sigma(\omega)$ (the origin $y = 0$ contributes $0$ since $|y|^2 \cdot |y|^{-1} \to 0$). Adding the initial-velocity Kirchhoff term $(Y(t) * (-J^N(0)))(x) = -\frac{t}{4\pi}\int_{\mathbb{S}^2}\chi^N(x - q_0 - t\omega)v(p_0)\,d\sigma(\omega)$ and using $\frac{\omega - (v_0\cdot\omega)v_0}{1 - v_0\cdot\omega} - v_0 = \frac{\omega - v_0}{1 - v_0\cdot\omega}$ produces $E'_0[\nu_0](t, x)$ in (4.15).
- In the interior $\{|y| < t\}$, differentiating $-\sum_{j=1}^3 \partial_{y_j}\bigl[(4\pi|y|)^{-1}(\delta_{jk} + \frac{(\omega_k - v_{r,k})v_{r,j}}{1 - v_r\cdot\omega})\bigr]$ splits into radial/angular derivatives of $(|y|, \omega)$—which equal $(4\pi|y|^2)^{-1}\frac{(1 - |v_r|^2)(\omega_k - v_{r,k})}{(1 - v_r\cdot\omega)^2}$—plus $t - |y|$ derivatives hitting $v_r(t - |y|)$, which combine with $-\chi^N(w)(4\pi|y|)^{-1}\dot{v}_{r,k}$ via $\frac{d}{ds}(\frac{\omega - v}{1 - v\cdot\omega}) = \frac{\omega \times ((\omega - v)\times \dot{v})}{(1 - v\cdot\omega)^2}$ to give $(4\pi|y|)^{-1}\mathbf{a}_{E,2}(\omega, P)[F]$. Converting $dy = \tau^2\,d\tau\,d\sigma(\omega)$ cancels $\tau^2 / |y|^2 = 1 = \tau^0$ in (4.16) and leaves $\tau^2 / |y| = \tau = \tau^1$ in (4.17). Applying the analogous identity to $\nabla_x \times [\chi^N(x - y - Q(s))v(P(s))]$ yields $B'_0, B_1, B_2$.

**Remark 4.2a (Exact Single-Static-Charge Identity Across the Initial Light-Cone Shell $\bigl||x - q_0| - t\bigr| < r_N$).** Consider a single stationary charge at $q_0 \in \mathbb{R}^3$ ($p_0 = 0$, $v(p_0) = 0$, $\mathcal{F} \equiv 0$, $E_{\mathrm{bg}} = B_{\mathrm{bg}} = 0$, $z := x - q_0$). Then $K_{E, \mathrm{bdry}}^N(t, z, 0) = +\frac{t}{4\pi}\int_{\mathbb{S}^2}\chi^N(z - t\omega)\omega\,d\sigma(\omega) = +K_{\mathrm{shell}}^N(t, z)$, which cancels $-K_{\mathrm{shell}}^N(t, z)$ in $K_{\mathrm{hom}}^N(t, z) = K_{\mathrm{ext}}^N(t, z) - K_{\mathrm{shell}}^N(t, z)$ identically, while $\mathbf{a}_{E, 1}(\omega, 0) = \omega$, $E_2 \equiv 0$, and $dy = \tau^2\,d\tau\,d\sigma(\omega)$ gives
$$E_1(t, x) = \int_0^t \frac{d\tau}{4\pi}\int_{\mathbb{S}^2} \chi^N(z - \tau\omega)\,\omega\,d\sigma(\omega) = \int_{|y| < t} \chi^N(z - y)\frac{y}{4\pi|y|^3}\,dy.$$
Summing $E_0 + E'_0 + E_1 + E_2 = \int_{|y| > t}\chi^N(z - y)\frac{y}{4\pi|y|^3}\,dy + \int_{|y| < t}\chi^N(z - y)\frac{y}{4\pi|y|^3}\,dy = E_{\mathrm{Coul}}[\delta_{q_0}](x)$ recovers the exact time-independent regularized Coulomb field for **every** $t > 0$ and $x \in \mathbb{R}^3$, including inside the shock shell $\bigl||x - q_0| - t\bigr| < r_N$ (verified numerically to $4.0 \times 10^{-16}$ alongside a relativistic moving charge $v_0 = 0.6$ to $1.3 \times 10^{-14}$ in Suite 4 of `verify_pc761.py`). $\square$

---

#### Lemma 4.3 (Backward Light-Cone Crossing Bound: $O(r_N^{-2})$ Range and $O(r_N^{-1})$ Variance of Full Single-Particle Retarded Functionals Including $(E'_0, B'_0)$)

Suppose all reference trajectories $s \mapsto \bigl(\overline{Q}(s; z_0), \overline{P}(s; z_0)\bigr)$ of (4.3) for $z_0 = (q_0, p_0) \in \operatorname{supp} f_0$ satisfy $|\overline{P}(s; z_0)| \le P_* < \infty$ (so $|\overline{v}(s; z_0)| \le v_* < 1$) and $|\overline{F}^N(s; z_0)| := |\dot{\overline{P}}(s; z_0)| \le A_* < \infty$ on $[0, T]$. Define the complete single-particle retarded field functional $\Psi_{t, x}^N(z_0) := \bigl(\Psi_{t, x}^{E, N}(z_0), \Psi_{t, x}^{B, N}(z_0)\bigr) \in \mathbb{R}^6$ at $(t, x) \in [0, T] \times B(0, \overline{r} + 1)$:
$$\begin{aligned}
\Psi_{t, x}^{E, N}(z_0) &:= K_{\mathrm{hom}}^N(t, x - q_0) + K_{E, \mathrm{bdry}}^N(t, x - q_0, p_0) \\
&\quad + \int_0^t K_E^{1, N}\bigl(t - s, x - \overline{Q}(s; z_0), \overline{P}(s; z_0)\bigr)\,ds + \int_0^t K_E^{2, N}\bigl(t - s, x - \overline{Q}(s; z_0), \overline{P}(s; z_0)\bigr)\bigl[\overline{F}^N(s; z_0)\bigr]\,ds, \\
\Psi_{t, x}^{B, N}(z_0) &:= K_{B, \mathrm{bdry}}^N(t, x - q_0, p_0) \\
&\quad + \int_0^t K_B^{1, N}\bigl(t - s, x - \overline{Q}(s; z_0), \overline{P}(s; z_0)\bigr)\,ds + \int_0^t K_B^{2, N}\bigl(t - s, x - \overline{Q}(s; z_0), \overline{P}(s; z_0)\bigr)\bigl[\overline{F}^N(s; z_0)\bigr]\,ds.
\end{aligned} \tag{4.18}$$
Then there exists a constant $C_\Psi = C_\Psi(T, \overline{r}, P_*, A_*, C_\rho) > 0$ independent of $N$, $t \in [0, T]$, and $x \in B(0, \overline{r} + 1)$ such that
$$\sup_{z_0 \in \operatorname{supp} f_0}\bigl|\Psi_{t, x}^N(z_0)\bigr| \le C_\Psi\,r_N^{-2}, \qquad \mathbb{E}_{z_0 \sim f_0}\Bigl[\bigl|\Psi_{t, x}^N(z_0)\bigr|^2\Bigr] \le C_\Psi\,r_N^{-1}. \tag{4.19}$$

#### Proof of Lemma 4.3

**Step 1 (Homogeneous and Glassey–Strauss boundary terms $K_{\mathrm{hom}}^N$, $K_{E, \mathrm{bdry}}^N$, $K_{B, \mathrm{bdry}}^N$).** By Lemma 4.1(3), $|K_{\mathrm{hom}}^N(t, x - q_0)| \le C_{\mathrm{hom}} r_N^{-2}$ and $\mathbb{E}_{z_0 \sim f_0}|K_{\mathrm{hom}}^N(t, x - q_0)|^2 \le \|\rho[f_0]\|_{L^\infty}\int_{B(0, \overline{r} + R_0 + 1)}|K_{\mathrm{hom}}^N(t, z)|^2\,dz \le C C_\rho r_N^{-1}$. For the initial light-cone boundary kernels in (4.15), every $z_0 = (q_0, p_0) \in \operatorname{supp} f_0$ has $|p_0| \le P_0 \le P_*$, so $|v(p_0)| \le v_* < 1$, $1 - v(p_0)\cdot\omega \ge 1 - v_* > 0$, $\bigl|\frac{\omega - v(p_0)}{1 - v(p_0)\cdot\omega}\bigr| \le \frac{2}{1 - v_*}$, and $\bigl|\frac{\omega \times (\omega - v(p_0))}{1 - v(p_0)\cdot\omega}\bigr| \le \frac{1}{1 - v_*}$. Because $\chi^N \ge 0$, both boundary kernels are dominated pointwise by the spherical-cap kernel $S^N(t, z)$ of Lemma 4.1(3):
$$\bigl|K_{E, \mathrm{bdry}}^N(t, z, p_0)\bigr| + \bigl|K_{B, \mathrm{bdry}}^N(t, z, p_0)\bigr| \le \frac{3}{1 - v_*}\,S^N(t, z). \tag{4.20}$$
Applying (4.10) immediately yields $\sup_{z_0}(|K_{E, \mathrm{bdry}}^N| + |K_{B, \mathrm{bdry}}^N|) \le \frac{3 C_{\mathrm{hom}}}{1 - v_*} r_N^{-2}$ and
$$\mathbb{E}_{z_0 \sim f_0}\Bigl[\bigl|K_{E, \mathrm{bdry}}^N(t, x - q_0, p_0)\bigr|^2 + \bigl|K_{B, \mathrm{bdry}}^N(t, x - q_0, p_0)\bigr|^2\Bigr] \le \frac{9 C_\rho}{(1 - v_*)^2}\int_{B(0, \overline{r} + R_0 + 1)} S^N(t, z)^2\,dz \le C_0'\,r_N^{-1}.$$

**Step 2 (Retarded velocity integral $I_1(z_0)$ and acceleration integral $I_2(z_0)$).** Let $I_1(z_0)$ denote the $(E_1, B_1)$ integral in (4.18) and $I_2(z_0)$ the $(E_2, B_2)$ integral. For $|\overline{P}(s; z_0)| \le P_*$, $|\mathbf{a}_{E, 1}(\omega, \overline{P})| + |\mathbf{a}_{B, 1}(\omega, \overline{P})| \le \frac{4}{(1 - v_*)^2} =: 4\pi C(P_*)$ and $|\mathbf{a}_{E, 2}(\omega, \overline{P})[\overline{F}^N]| + |\mathbf{a}_{B, 2}(\omega, \overline{P})[\overline{F}^N]| \le \frac{4 A_*}{(1 - v_*)^2} =: 4\pi C'(P_*, A_*)$. Passing from $(\tau, \omega) \in (0, t) \times \mathbb{S}^2$ to $3\mathrm{D}$ Cartesian retarded cone coordinates $y = \tau\omega \in B(0, t)$ ($dy = \tau^2\,d\tau\,d\sigma(\omega)$, so $d\sigma(\omega)\,d\tau = \frac{dy}{|y|^2}$ in (4.16) and $\tau\,d\sigma(\omega)\,d\tau = \frac{dy}{|y|}$ in (4.17)), define the subluminal retarded map
$$\Phi_{z_0}(y) := x - y - \overline{Q}(t - |y|; z_0), \qquad D\Phi_{z_0}(y) = -\Bigl(I_3 - \overline{v}(t - |y|; z_0) \otimes \frac{y}{|y|}\Bigr), \quad \bigl|\det D\Phi_{z_0}(y)\bigr| = 1 - \overline{v}(t - |y|; z_0)\cdot\frac{y}{|y|} \ge 1 - v_* > 0. \tag{4.21}$$
For all $y_1, y_2 \in \mathbb{R}^3$, $|\Phi_{z_0}(y_1) - \Phi_{z_0}(y_2)| \ge |y_1 - y_2| - |\overline{Q}(t - |y_1|; z_0) - \overline{Q}(t - |y_2|; z_0)| \ge (1 - v_*)|y_1 - y_2|$, so $\Phi_{z_0} : \mathbb{R}^3 \to \mathbb{R}^3$ is a global bi-Lipschitz homeomorphism (and $C^1$ diffeomorphism on $\mathbb{R}^3 \setminus \{0\}$), and
$$\bigl|I_1(z_0)\bigr| \le C(P_*)\int_{|y| < t} \chi^N\bigl(\Phi_{z_0}(y)\bigr)\,\frac{dy}{|y|^2}. \tag{4.22}$$
Let $w_* := \Phi_{z_0}(0) = x - \overline{Q}(t; z_0)$ be the present-time separation at time $t$. On $\operatorname{supp}(\chi^N \circ \Phi_{z_0})$, $|\Phi_{z_0}(y)| \le r_N$, so $(1 - v_*)|y| \le |\Phi_{z_0}(y) - w_*| \le |w_*| + r_N$ and $|w_*| \le |\Phi_{z_0}(y)| + (1 + v_*)|y| \le r_N + (1 + v_*)|y|$:
- *Far zone ($|w_*| \ge 2 r_N$):* Every $y \in \operatorname{supp}(\chi^N \circ \Phi_{z_0})$ satisfies $|y| \ge \frac{|w_*| - r_N}{1 + v_*} \ge \frac{|w_*|}{2(1 + v_*)}$, and changing variables $w = \Phi_{z_0}(y)$ with $|\det D\Phi_{z_0}| \ge 1 - v_*$ gives $\int_{\mathbb{R}^3}\chi^N(\Phi_{z_0}(y))\,dy \le (1 - v_*)^{-1}\int_{\mathbb{R}^3}\chi^N(w)\,dw = (1 - v_*)^{-1}$, whence
  $$\bigl|I_1(z_0)\bigr| \le \frac{4(1 + v_*)^2 C(P_*)}{1 - v_*}\,\frac{1}{|x - \overline{Q}(t; z_0)|^2} \qquad \bigl(|x - \overline{Q}(t; z_0)| \ge 2 r_N\bigr). \tag{4.23}$$
- *Near zone ($|w_*| < 2 r_N$):* Every $y \in \operatorname{supp}(\chi^N \circ \Phi_{z_0})$ satisfies $|y| < \frac{3 r_N}{1 - v_*}$, and $\chi^N(\Phi_{z_0}(y)) \le \|\chi\|_{L^\infty} r_N^{-3}$, so
  $$\bigl|I_1(z_0)\bigr| \le C(P_*)\,\|\chi\|_{L^\infty} r_N^{-3}\int_{|y| < 3 r_N/(1 - v_*)} \frac{dy}{|y|^2} = \frac{12\pi\|\chi\|_{L^\infty} C(P_*)}{1 - v_*}\,r_N^{-2}. \tag{4.24}$$

Because $\overline{Q}(t; z_0)$ under $z_0 \sim f_0$ has spatial density $\rho[f^N(t)](q)$ with $\|\rho[f^N(t)]\|_{L^\infty} \le C_\rho$ and support in $B(0, \overline{r})$, integrating the square of (4.23)–(4.24) yields
$$\mathbb{E}_{z_0 \sim f_0}\Bigl[\bigl|I_1(z_0)\bigr|^2\Bigr] \le C_{1,*} C_\rho \Bigl(\int_{|x - q| < 2 r_N} r_N^{-4}\,dq + \int_{2 r_N \le |x - q| \le 2\overline{r}} \frac{dq}{|x - q|^4}\Bigr) \le C'_{1,*} C_\rho\,r_N^{-1}. \tag{4.25}$$
By the identical bi-Lipschitz decomposition with weight $|y|^{-1}$ in place of $|y|^{-2}$, $|I_2(z_0)| \le C_2\min(r_N^{-1}, |x - \overline{Q}(t; z_0)|^{-1}) \le C_2 r_N^{-2}$ and $\mathbb{E}_{z_0 \sim f_0}[|I_2(z_0)|^2] \le C'_2 C_\rho \int_{|x - q| \le 2\overline{r}} |x - q|^{-2}\,dq \le C''_2 \le C''_2 r_N^{-1}$. Combining Steps 1 and 2 proves (4.19). $\square$

---

### Step 4.2: Two-Level 4D Spacetime-Grid Discretization and Maxwell Time-Space Lipschitz Bridge

We next construct a single time-independent high-probability event $\mathcal{G}_N \subset \mathbb{R}^{6N}$ simultaneously controlling continuous-time ball occupancy and $4\mathrm{D}$-grid electromagnetic field fluctuations across the entire sub-critical interval $\gamma \in (0, \frac{1}{3})$.

#### Proposition 4.4 (High-Probability Event $\mathcal{G}_N$ for All $\gamma \in (0, \frac{1}{3})$)

Let $\gamma \in (0, \frac{1}{3})$ and fix $\delta_0 \in \bigl(0, \frac{1}{2}(1 - 3\gamma)\bigr)$. There exists an event $\mathcal{G}_N \subset \mathbb{R}^{6N}$ satisfying
$$\mathbb{P}_0(\mathcal{G}_N) \ge 1 - C_G \exp\bigl(-c_G N^\eta\bigr), \qquad \eta := \min\bigl(1 - 3\gamma,\, 2\delta_0\bigr) > 0, \tag{4.26}$$
such that for every initial configuration $Z_0 \in \mathcal{G}_N$:
1. **Uniform continuous-time ball-occupancy bounds for both $\mu_t^N[Z_0]$ and $\overline{\mu}_t^N[Z_0]$:**
   $$\sup_{t \in [0, T],\, x \in \mathbb{R}^3}\bigl(\rho[\overline{\mu}_t^N[Z_0]]\bigr)\bigl(B(x, r_N)\bigr) \le C_{\mathrm{occ}}\,r_N^3, \qquad \sup_{t \in [0, \tau_N(Z_0)],\, x \in \mathbb{R}^3}\bigl(\rho[\mu_t^N[Z_0]]\bigr)\bigl(B(x, r_N)\bigr) \le C_{\mathrm{occ}}\,r_N^3, \tag{4.27}$$
   and consequently, by Lemma 1.1(3), for every multi-index $|\alpha| \le 2$ and $t \in [0, \tau_N(Z_0)]$ (and all $t \in [0, T]$ for $\overline{\mu}_t^N$),
   $$\bigl\|D_x^\alpha\bigl(\chi^N * \rho[\mu_t^N[Z_0]]\bigr)\bigr\|_{L^\infty(\mathbb{R}^3)} + \bigl\|D_x^\alpha\bigl(\chi^N * j[\mu_t^N[Z_0]]\bigr)\bigr\|_{L^\infty(\mathbb{R}^3)} \le C'_{\mathrm{occ}}\,r_N^{-|\alpha|}. \tag{4.28}$$
2. **Uniform random-fluctuation bound for $(E^{\overline{Z}} - E^{\mu^N}, B^{\overline{Z}} - B^{\mu^N})$ on a $4\mathrm{D}$ spacetime grid of mesh $N^{-2}$:** Let $(E^{\overline{Z}}, B^{\overline{Z}})$ be the electromagnetic field generated via (4.14) by the i.i.d. reference empirical measure $\overline{\mu}_t^N[Z_0]$ with reference force $\overline{F}^N(s, q, p) = (\chi^N * E^{\mu^N})(s, q) + v(p)\times(\chi^N * B^{\mu^N})(s, q)$ and initial data $(E^N(0), B^N(0))$. By linearity of (4.14) and $\mathbb{E}_0[\overline{\mu}_t^N] = f^N(t)$, $(E^{\overline{Z}} - E^{\mu^N}, B^{\overline{Z}} - B^{\mu^N})(t, x) = \frac{1}{N}\sum_{i=1}^N \bigl(\Psi_{t, x}^N(z_i^0) - \mathbb{E}_0[\Psi_{t, x}^N(z_i^0)]\bigr)$. On the finite $4\mathrm{D}$ spacetime grid
   $$\mathcal{T}_N := \bigl([0, T] \cap N^{-2}\mathbb{Z}\bigr) \cup \{T\}, \qquad \mathcal{X}_N := B(0, \overline{r} + 1) \cap (N^{-2}\mathbb{Z})^3 \qquad \bigl(|\mathcal{T}_N \times \mathcal{X}_N| \le C_{\mathrm{grid}} T \overline{r}^3 N^8\bigr), \tag{4.29}$$
   every $Z_0 \in \mathcal{G}_N$ satisfies simultaneously at all $(t_m, x_k) \in \mathcal{T}_N \times \mathcal{X}_N$:
   $$\bigl|E^{\overline{Z}}(t_m, x_k) - E^{\mu^N}(t_m, x_k)\bigr| + \bigl|B^{\overline{Z}}(t_m, x_k) - B^{\mu^N}(t_m, x_k)\bigr| \le N^{-\frac{1}{2}(1 - \gamma) + \delta_0}. \tag{4.30}$$

#### Proof of Proposition 4.4

**Part 1 (Spacetime ball-occupancy net at mesh $\frac{1}{2}r_N$).** Choose a time grid $\mathcal{T}_N^{\mathrm{occ}} \subset [0, T]$ of spacing at most $\frac{1}{2}r_N$ ($|\mathcal{T}_N^{\mathrm{occ}}| \le 2 T r_N^{-1} + 2$) and a spatial $\frac{1}{2}r_N$-net $\mathcal{X}_N^{\mathrm{occ}} \subset B(0, \overline{r} + 2)$ covering $B(0, \overline{r} + 1)$ ($|\mathcal{X}_N^{\mathrm{occ}}| \le C(\overline{r}) r_N^{-3}$), so $|\mathcal{T}_N^{\mathrm{occ}} \times \mathcal{X}_N^{\mathrm{occ}}| \le C_1 T \overline{r}^3 N^{4\gamma}$. At each $(t_m, x_k) \in \mathcal{T}_N^{\mathrm{occ}} \times \mathcal{X}_N^{\mathrm{occ}}$, the indicators $\xi_i := \mathbf{1}_{\{\overline{Q}_i(t_m) \in B(x_k, 3 r_N)\}}$ ($i = 1, \dots, N$) are i.i.d. Bernoulli random variables of mean $p_{m, k} = \int_{B(x_k, 3 r_N)} \rho[f^N(t_m)](q)\,dq \le 36\pi C_\rho r_N^3 =: \overline{p}_N$. Bernstein's inequality yields
$$\mathbb{P}_0\Bigl(\frac{1}{N}\sum_{i=1}^N \xi_i > 2\overline{p}_N\Bigr) \le \exp\Bigl(-\frac{3}{8} N \overline{p}_N\Bigr) = \exp\bigl(-c_1 N^{1 - 3\gamma}\bigr), \qquad c_1 := \frac{27\pi}{2}C_\rho > 0,$$
with $1 - 3\gamma > 0$. Union-bounding over $|\mathcal{T}_N^{\mathrm{occ}} \times \mathcal{X}_N^{\mathrm{occ}}| \le C_1 T \overline{r}^3 N^{4\gamma}$ points yields an event $\mathcal{G}_N^{(1)}$ with $\mathbb{P}_0(\mathcal{G}_N^{(1)}) \ge 1 - C'_1\exp(-\frac{1}{2}c_1 N^{1 - 3\gamma})$ on which $\frac{1}{N}\sum_{i=1}^N \mathbf{1}_{\{\overline{Q}_i(t_m) \in B(x_k, 3 r_N)\}} \le 72\pi C_\rho r_N^3$ simultaneously. For any $Z_0 \in \mathcal{G}_N^{(1)}$, any $x \in B(0, \overline{r} + 1)$ (outside which occupancy of $B(x, r_N)$ vanishes), and nearest $(t_m, x_k) \in \mathcal{T}_N^{\mathrm{occ}} \times \mathcal{X}_N^{\mathrm{occ}}$ ($|t - t_m| \le \frac{1}{2}r_N$, $|x - x_k| \le \frac{1}{2}r_N$):
- For every $t \in [0, T]$, $\overline{Q}_i(t) \in B(x, r_N) \implies |\overline{Q}_i(t_m) - x_k| \le |\overline{Q}_i(t_m) - \overline{Q}_i(t)| + |\overline{Q}_i(t) - x| + |x - x_k| < \frac{1}{2}r_N + r_N + \frac{1}{2}r_N = 2 r_N < 3 r_N$;
- For every $t \in [0, \tau_N(Z_0)]$, $|Q_i(t) - \overline{Q}_i(t)| \le J_t^N(Z_0) \le r_N$, so $Q_i(t) \in B(x, r_N) \implies |\overline{Q}_i(t_m) - x_k| < 3 r_N$.
This proves both bounds in (4.27) with $C_{\mathrm{occ}} := 72\pi C_\rho$, and Lemma 1.1(3) implies (4.28).

**Part 2 (Variance-sensitive Bernstein LLN on $\mathcal{T}_N \times \mathcal{X}_N$).** Fix $(t_m, x_k) \in \mathcal{T}_N \times \mathcal{X}_N$ and one component $\ell \in \{1, \dots, 6\}$ of $\Psi_{t_m, x_k}^N$. Let $W_i := \Psi_{t_m, x_k, \ell}^N(z_i^0) - \mathbb{E}_0[\Psi_{t_m, x_k, \ell}^N(z_i^0)]$. By Lemma 4.3 (4.19), $|W_i| \le 2 C_\Psi N^{2\gamma}$ and $\operatorname{Var}(W_i) \le C_\Psi N^\gamma$. At threshold $u_N := \frac{1}{6} N^{-\frac{1}{2}(1 - \gamma) + \delta_0}$, Bernstein's inequality gives
$$\mathbb{P}_0\Bigl(\Bigl|\frac{1}{N}\sum_{i=1}^N W_i\Bigr| > u_N\Bigr) \le 2\exp\Bigl(-\frac{\frac{1}{2} N^2 u_N^2}{C_\Psi N^{1 + \gamma} + \frac{2}{3} C_\Psi N^{1 + 2\gamma} u_N}\Bigr). \tag{4.31}$$
Here $\frac{1}{2} N^2 u_N^2 = \frac{1}{72} N^{1 + \gamma + 2\delta_0}$, while the range term in the denominator is $\frac{1}{9} C_\Psi N^{\frac{1}{2} + \frac{5}{2}\gamma + \delta_0}$, which is strictly smaller in exponent than the variance term $C_\Psi N^{1 + \gamma}$ because $(1 + \gamma) - (\frac{1}{2} + \frac{5}{2}\gamma + \delta_0) = \frac{1}{2}(1 - 3\gamma) - \delta_0 > 0$. Taking a union bound over $6$ components and $|\mathcal{T}_N \times \mathcal{X}_N| \le C_{\mathrm{grid}} T \overline{r}^3 N^8$ points ($8\log N \ll N^{2\delta_0}$) yields $\mathcal{G}_N^{(2)}$ with $\mathbb{P}_0(\mathcal{G}_N^{(2)}) \ge 1 - C_2\exp(-\frac{1}{2}c_2 N^{2\delta_0})$ satisfying (4.30). Setting $\mathcal{G}_N := \mathcal{G}_N^{(1)} \cap \mathcal{G}_N^{(2)}$ proves Proposition 4.4. $\square$

---

### Step 4.3: Maxwell Time-Space Lipschitz Bridge, Self-Contained Deterministic Proof of Trajectory-Coupling Estimate `(4.37)`, and Logarithmic Grönwall Closure

Because $\frac{d}{dt}\overline{Q}_i(t) = v(\overline{P}_i(t))$ satisfies the exact continuity equation $\partial_t(\chi^N * \rho[\overline{\mu}_t^N]) + \nabla_x \cdot (\chi^N * j[\overline{\mu}_t^N]) = 0$ and $(E^{\overline{Z}}(0), B^{\overline{Z}}(0)) = (E^N(0), B^N(0))$ satisfies Gauss's laws $\nabla_x \cdot E^{\overline{Z}}(0) = \chi^N * \rho[\overline{\mu}_0^N]$ and $\nabla_x \cdot B^{\overline{Z}}(0) = 0$, Lemma 4.2 identifies $(E^{\overline{Z}}, B^{\overline{Z}})$ as the unique classical Maxwell solution driven by $\chi^N * j[\overline{\mu}_t^N]$:
$$\partial_t E^{\overline{Z}} = \nabla_x \times B^{\overline{Z}} - \chi^N * j[\overline{\mu}_t^N], \qquad \partial_t B^{\overline{Z}} = -\nabla_x \times E^{\overline{Z}}, \qquad \nabla_x \cdot E^{\overline{Z}} = \chi^N * \rho[\overline{\mu}_t^N], \qquad \nabla_x \cdot B^{\overline{Z}} = 0. \tag{4.32}$$

#### Lemma 4.5 (Deterministic Maxwell Spacetime-Lipschitz Bridge of $(E^{\overline{Z}} - E^{\mu^N}, B^{\overline{Z}} - B^{\mu^N})$ from $\mathcal{T}_N \times \mathcal{X}_N$ to Continuous $[0, T] \times B(0, \overline{r})$)

For every $Z_0 \in \mathcal{G}_N$:
1. **Uniform spatial and temporal Lipschitz bound $O(r_N^{-2})$ on $[0, T] \times B(0, \overline{r} + 1)$:** By (4.27) and Lemma 1.1(3),
   $$\sup_{t \in [0, T]}\;\max_{|\alpha| \le 2}\;r_N^{|\alpha|}\Bigl(\bigl\|D_x^\alpha\bigl(\chi^N * \rho[\overline{\mu}_t^N]\bigr)\bigr\|_{L^\infty(\mathbb{R}^3)} + \bigl\|D_x^\alpha\bigl(\chi^N * j[\overline{\mu}_t^N]\bigr)\bigr\|_{L^\infty(\mathbb{R}^3)}\Bigr) \le C_1. \tag{4.33}$$
   Differentiating (4.14) once in $x_j$ (compare Lazarovici `arXiv:1602.07251`, Proposition 8.6) gives
   $$\sup_{t \in [0, T]}\Bigl(\bigl\|\nabla_x\bigl(E^{\overline{Z}}(t) - E^{\mu^N}(t)\bigr)\bigr\|_{L^\infty(B(0, \overline{r}+1))} + \bigl\|\nabla_x\bigl(B^{\overline{Z}}(t) - B^{\mu^N}(t)\bigr)\bigr\|_{L^\infty(B(0, \overline{r}+1))}\Bigr) \le C_2\,r_N^{-2}, \tag{4.34}$$
   and subtracting Maxwell's PDE for $(E^{\mu^N}, B^{\mu^N})$ from (4.32) converts spatial $C^1$ control directly into temporal $C^1$ control:
   $$\begin{aligned}
   \bigl\|\partial_t\bigl(E^{\overline{Z}} - E^{\mu^N}\bigr)\bigr\|_{L^\infty([0, T] \times B(0, \overline{r}+1))} &\le \bigl\|\nabla_x \times (B^{\overline{Z}} - B^{\mu^N})\bigr\|_{L^\infty} + \bigl\|\chi^N * j[\overline{\mu}^N]\bigr\|_{L^\infty} + \bigl\|\chi^N * j[f^N]\bigr\|_{L^\infty} \le C_3\,r_N^{-2}, \\
   \bigl\|\partial_t\bigl(B^{\overline{Z}} - B^{\mu^N}\bigr)\bigr\|_{L^\infty([0, T] \times B(0, \overline{r}+1))} &= \bigl\|\nabla_x \times (E^{\overline{Z}} - E^{\mu^N})\bigr\|_{L^\infty} \le C_3\,r_N^{-2}.
   \end{aligned} \tag{4.35}$$
2. **Continuous-$(t, x)$ fluctuation bound on $[0, T] \times B(0, \overline{r})$:** Bridging any $(t, x) \in [0, T] \times B(0, \overline{r})$ to the nearest $(t_m, x_k) \in \mathcal{T}_N \times \mathcal{X}_N$ ($|t - t_m| \le N^{-2}$, $|x - x_k| \le \sqrt{3}N^{-2}$) via (4.30), (4.34), and (4.35) yields, for all $N \ge N_2$,
   $$\bigl|E^{\overline{Z}}(t, x) - E^{\mu^N}(t, x)\bigr| + \bigl|B^{\overline{Z}}(t, x) - B^{\mu^N}(t, x)\bigr| \le N^{-\frac{1}{2}(1 - \gamma) + \delta_0} + C_4 N^{-2 + 2\gamma} \le 2 N^{-\frac{1}{2}(1 - \gamma) + \delta_0}, \tag{4.36}$$
   since $2 - 2\gamma > \frac{4}{3} > \frac{1}{2}(1 - \gamma) - \delta_0$ for all $\gamma \in (0, \frac{1}{3})$.

#### Proof of Lemma 4.5

To verify (4.34) explicitly across all four terms of (4.14): since $\|E^{\mu^N}(t)\|_{W^{1,\infty}} + \|B^{\mu^N}(t)\|_{W^{1,\infty}} \le C M_*$, it suffices to bound $\nabla_x E^{\overline{Z}}(t)$ and $\nabla_x B^{\overline{Z}}(t)$. First, for $E_0[\rho[\overline{\mu}_0^N]](t) = \partial_t Y(t) * E_{\mathrm{Coul}}[\rho[\overline{\mu}_0^N]]$, standard Newtonian potential estimates with $\tilde{\rho}_0 := \chi^N * \rho[\overline{\mu}_0^N]$ ($\operatorname{supp}\tilde{\rho}_0 \subset B(0, R_0 + 1)$, $\|\tilde{\rho}_0\|_{L^\infty} \le C_1$, $\|\nabla\tilde{\rho}_0\|_{L^\infty} \le C_1 r_N^{-1}$, $\|D^2\tilde{\rho}_0\|_{L^\infty} \le C_1 r_N^{-2}$ by (4.33)) give $\|\nabla_x E_{\mathrm{Coul}}[\rho[\overline{\mu}_0^N]]\|_{L^\infty} \le C(1 + \log(r_N^{-1}))$ and $\|D_x^2 E_{\mathrm{Coul}}[\rho[\overline{\mu}_0^N]]\|_{L^\infty} \le C r_N^{-1}(1 + \log(r_N^{-1}))$, so $\partial_{x_j}(\partial_t Y(t) * E_{\mathrm{Coul}}) = \frac{1}{4\pi}\int_{\mathbb{S}^2}(\partial_{x_j} E_{\mathrm{Coul}})(x - t\omega)\,d\sigma(\omega) - \frac{t}{4\pi}\int_{\mathbb{S}^2}(\omega\cdot\nabla_x\partial_{x_j} E_{\mathrm{Coul}})(x - t\omega)\,d\sigma(\omega)$ is bounded in $L^\infty$ by $C(1 + T)r_N^{-1}\log(r_N^{-1}) \le C r_N^{-2}$. Second, in $E'_0, B'_0$ (4.15), $E_1, B_1$ (4.16), and $E_2, B_2$ (4.17), differentiating once in $x_j$ places $\partial_{x_j}$ directly onto $\chi^N(x - \tau\omega - q)$; for every fixed $(\tau, \omega) \in [0, t] \times \mathbb{S}^2$, (4.27) gives $\int_{\mathbb{R}^6} |\partial_{x_j}\chi^N(x - \tau\omega - q)|\,d\overline{\mu}_{t - \tau}^N(q, p) \le \|\nabla\chi\|_{L^\infty} r_N^{-4}\cdot C_{\mathrm{occ}} r_N^3 = C r_N^{-1}$. Because the angular factors in (4.15)–(4.17) are bounded on $|p| \le P_*$ (with $|\overline{F}^N| \le A_*$) and the radial weights $t$, $1$, and $\tau$ are nonsingular on $[0, t]$, integrating over $\mathbb{S}^2$ (for $E'_0, B'_0$) and $[0, t] \times \mathbb{S}^2$ (for $E_1, B_1, E_2, B_2$) bounds $\|\nabla_x(E'_0, B'_0)\|_{L^\infty} + \|\nabla_x(E_1, B_1)\|_{L^\infty} + \|\nabla_x(E_2, B_2)\|_{L^\infty} \le C(T + T^2) r_N^{-1} \le C' r_N^{-2}$, establishing (4.34), (4.35), and (4.36). $\square$

---

#### Lemma 4.6 (Deterministic Trajectory-Coupling Field Estimate Between $(E^N, B^N)$ and $(E^{\overline{Z}}, B^{\overline{Z}})$ Under Ball-Occupancy `(4.27)` Alone)

*(Note: In Lazarovici `arXiv:1602.07251`, Section 10, Lemma 10.2 and subsequent bounds estimated trajectory-difference fields using auxiliary law-of-large-numbers events restricted to small $\gamma$. Here we establish `(4.37)` deterministically across every $\gamma \in (0, \frac{1}{3})$ using solely the ball-occupancy bound `(4.27)` and $\sup_{0 \le s \le t}\max_i |Q_i(s) - \overline{Q}_i(s)| \le r_N$.)*

Let $\gamma \in (0, \frac{1}{3})$. There exists a constant $C_5 = C_5(T, \overline{r}, P_*, M_*, C_{\mathrm{occ}}) > 0$ independent of $N$ such that for every $Z_0 \in \mathcal{G}_N$ and every $t \in [0, \tau_N(Z_0)]$:
$$\begin{aligned}
\bigl\|(E^N - E^{\overline{Z}})(t)\bigr\|_{L^\infty(B(0, \overline{r}))} + \bigl\|(B^N - B^{\overline{Z}})(t)\bigr\|_{L^\infty(B(0, \overline{r}))}
&\le C_5 \log\bigl(r_N^{-1}\bigr)\sup_{0 \le s \le t}\max_{1 \le i \le N}\bigl|Q_i(s) - \overline{Q}_i(s)\bigr| \\
&\quad + C_5 \int_0^t \max_{1 \le i \le N}\bigl|P_i(s) - \overline{P}_i(s)\bigr|\,ds \\
&\quad + C_5 \int_0^t \Bigl(\bigl\|(E^N - E^{\mu^N})(s)\bigr\|_{L^\infty(B(0, \overline{r}))} + \bigl\|(B^N - B^{\mu^N})(s)\bigr\|_{L^\infty(B(0, \overline{r}))}\Bigr)\,ds.
\end{aligned} \tag{4.37}$$

#### Proof of Lemma 4.6

At $t = 0$, $(E^N(0), B^N(0)) = (E^{\overline{Z}}(0), B^{\overline{Z}}(0))$ so (4.37) holds trivially. Fix $t \in (0, \tau_N(Z_0)]$ and $x \in B(0, \overline{r})$, and write $\delta Q_i(s) := Q_i(s) - \overline{Q}_i(s)$ and $\delta P_i(s) := P_i(s) - \overline{P}_i(s)$ for $s \in [0, t]$. Since $t \le \tau_N(Z_0)$, we have $|\delta Q_i(s)| \le r_N \le 3^{-\gamma} < 1$, $|P_i(s)|, |\overline{P}_i(s)| \le P_* + 1$, and $|v(P_i(s))|, |v(\overline{P}_i(s))| \le v_*' < 1$ for all $s \in [0, t]$ and $1 \le i \le N$.

**Part 1 (Identical cancellation at $s = 0$ of $E_{\mathrm{bg}}, E_0, E'_0$ and $B_{\mathrm{bg}}, B'_0$, and uniform interpolated smeared-density bound).** Because $(Q_i(0), P_i(0)) = (\overline{Q}_i(0), \overline{P}_i(0)) = (q_i^0, p_i^0)$ for all $i = 1, \dots, N$, we have $\mu_0^N[Z_0] = \overline{\mu}_0^N[Z_0]$. Consequently, in the Glassey–Strauss representation (4.14), the free background $(E_{\mathrm{bg}}, B_{\mathrm{bg}})$, the homogeneous Coulomb wave $E_0[\rho[\mu_0^N]]$, and the initial light-cone boundary wave $(E'_0[\mu_0^N], B'_0[\mu_0^N])$ cancel identically in $(E^N - E^{\overline{Z}}, B^N - B^{\overline{Z}})(t, x)$. Passing to $3\mathrm{D}$ Cartesian retarded cone coordinates $y = (t - s)\omega \in B(0, t)$ ($\tau = |y| = t - s \in (0, t)$, $\omega = y/|y|$, $dy = \tau^2\,d\tau\,d\sigma(\omega)$), we decompose $(E^N - E^{\overline{Z}})(t, x) = \frac{1}{N}\sum_{i=1}^N \bigl(\Delta_{i, 1}^{\mathrm{mom}} + \Delta_{i, 1}^{\mathrm{pos}} + \Delta_{i, 2}^{\mathrm{force}} + \Delta_{i, 2}^{\mathrm{pos}}\bigr)$ (and identically for $B^N - B^{\overline{Z}}$ with $\mathbf{a}_{B, 1}, \mathbf{a}_{B, 2}$ in place of $\mathbf{a}_{E, 1}, \mathbf{a}_{E, 2}$), where
$$\Delta_{i, 1}^{\mathrm{mom}} := \int_{|y| < t} \chi^N\bigl(x - y - Q_i(t - |y|)\bigr)\,\frac{\mathbf{a}_{E, 1}(\omega, P_i(t - |y|)) - \mathbf{a}_{E, 1}(\omega, \overline{P}_i(t - |y|))}{4\pi |y|^2}\,dy,$$
$$\Delta_{i, 1}^{\mathrm{pos}} := \int_{|y| < t} \Bigl(\chi^N\bigl(x - y - Q_i(t - |y|)\bigr) - \chi^N\bigl(x - y - \overline{Q}_i(t - |y|)\bigr)\Bigr)\,\frac{\mathbf{a}_{E, 1}(\omega, \overline{P}_i(t - |y|))}{4\pi |y|^2}\,dy,$$
$$\Delta_{i, 2}^{\mathrm{force}} := \int_{|y| < t} \chi^N\bigl(x - y - Q_i(t - |y|)\bigr)\,\frac{\mathbf{a}_{E, 2}(\omega, P_i(s))[\dot{P}_i(s)] - \mathbf{a}_{E, 2}(\omega, \overline{P}_i(s))[\dot{\overline{P}}_i(s)]}{4\pi |y|}\Big|_{s = t - |y|}\,dy,$$
$$\Delta_{i, 2}^{\mathrm{pos}} := \int_{|y| < t} \Bigl(\chi^N\bigl(x - y - Q_i(t - |y|)\bigr) - \chi^N\bigl(x - y - \overline{Q}_i(t - |y|)\bigr)\Bigr)\,\frac{\mathbf{a}_{E, 2}(\omega, \overline{P}_i(s))[\dot{\overline{P}}_i(s)]}{4\pi |y|}\Big|_{s = t - |y|}\,dy.$$
For any $\theta \in [0, 1]$, define the convexly interpolated trajectory $Q_i^\theta(s) := (1 - \theta)\overline{Q}_i(s) + \theta Q_i(s)$. Since $|Q_i^\theta(s) - \overline{Q}_i(s)| = \theta |\delta Q_i(s)| \le r_N$ for all $s \in [0, t]$, $Q_i^\theta(s) \in B(w, r_N)$ implies $\overline{Q}_i(s) \in B(w, 2 r_N)$. Covering $B(w, 2 r_N)$ by $27$ balls of radius $r_N$ and invoking (4.27) yields $\frac{1}{N}\sum_{i=1}^N \mathbf{1}_{\{\overline{Q}_i(s) \in B(w, 2 r_N)\}} \le 27 C_{\mathrm{occ}} r_N^3$ and hence the uniform smeared-density bound
$$\sup_{\theta \in [0, 1],\, s \in [0, t],\, w \in \mathbb{R}^3}\;\frac{1}{N}\sum_{i=1}^N \chi^N\bigl(w - Q_i^\theta(s)\bigr) \le 27 C_{\mathrm{occ}}\|\chi\|_{L^\infty} =: C_{\mathrm{occ}}'.$$

**Part 2 (Momentum differences $\frac{1}{N}\sum_{i=1}^N \Delta_{i, 1}^{\mathrm{mom}}$).** On $|p|, |\bar{p}| \le P_* + 1$ ($1 - v\cdot\omega \ge 1 - v_*' > 0$), $p \mapsto \mathbf{a}_{E, 1}(\omega, p)$ is smooth with uniform Lipschitz constant $L_{a, 1}(P_*)$, so $|\mathbf{a}_{E, 1}(\omega, P_i(s)) - \mathbf{a}_{E, 1}(\omega, \overline{P}_i(s))| \le L_{a, 1}|\delta P_i(s)|$. Summing over $i$ via $\frac{1}{N}\sum_{i=1}^N \chi^N(x - y - Q_i(t - |y|)) \le C_{\mathrm{occ}}'$ ($\theta = 1$) and writing $\frac{dy}{4\pi|y|^2} = \frac{1}{4\pi}\,d\sigma(\omega)\,d\tau$ gives
$$\left|\frac{1}{N}\sum_{i=1}^N \Delta_{i, 1}^{\mathrm{mom}}\right| \le C_{\mathrm{occ}}' L_{a, 1}\int_0^t \max_{1 \le j \le N}\bigl|\delta P_j(t - \tau)\bigr|\,d\tau = C_{\mathrm{occ}}' L_{a, 1}\int_0^t \max_{1 \le j \le N}\bigl|\delta P_j(s)\bigr|\,ds.$$

**Part 3 (Differing retarded evaluations and contribution near $s = 0$ in the velocity kernel $\frac{1}{N}\sum_{i=1}^N \Delta_{i, 1}^{\mathrm{pos}}$).** Set $\rho_{\mathrm{cut}} := \min(t, 2 r_N)$ and split $\{|y| < t\}$ into the near-observer ball $\{|y| \le \rho_{\mathrm{cut}}\}$ and (when $t > 2 r_N$) the outer shell $\{2 r_N < |y| < t\}$:
- *Near-observer ball $\{|y| \le \rho_{\mathrm{cut}}\}$ (which covers the entire integration domain $\{|y| < t\}$ whenever $0 < t \le 2 r_N$, i.e. near $s = 0$ at small times):* Because $|\delta Q_i(s)| \le r_N$, the mean value theorem gives $|\chi^N(x - y - Q_i(s)) - \chi^N(x - y - \overline{Q}_i(s))| \le \|\nabla\chi\|_{L^\infty} r_N^{-4}|\delta Q_i(s)|\mathbf{1}_{\{\overline{Q}_i(s) \in B(x - y, 2 r_N)\}}$. Summing over $i$ via $\frac{1}{N}\sum_i \mathbf{1}_{\{\overline{Q}_i(s) \in B(x - y, 2 r_N)\}} \le 27 C_{\mathrm{occ}} r_N^3$ and integrating $\frac{dy}{4\pi|y|^2} = \frac{1}{4\pi}\,d\sigma(\omega)\,d\tau$ over $\tau \in (0, \rho_{\mathrm{cut}})$ ($\rho_{\mathrm{cut}} \le 2 r_N$) cancels $r_N^{-1}\cdot 2 r_N = 2$:
  $$\left|\frac{1}{N}\sum_{i=1}^N \Delta_{i, 1}^{\mathrm{pos}}\Big|_{\{|y| \le \rho_{\mathrm{cut}}\}}\right| \le C\cdot 27 C_{\mathrm{occ}}\|\nabla\chi\|_{L^\infty} r_N^{-1}\int_0^{\rho_{\mathrm{cut}}} \max_{1 \le j \le N}\bigl|\delta Q_j(t - \tau)\bigr|\,d\tau \le C'\sup_{0 \le s \le t}\max_{1 \le j \le N}\bigl|\delta Q_j(s)\bigr|.$$
- *Outer shell $\{2 r_N < |y| < t\}$ (when $t > 2 r_N$, accounting for differing retarded evaluations along $Q_i(t - |y|)$ versus $\overline{Q}_i(t - |y|)$ and the $s = 0$ outer boundary $\{|y| = t\}$):* Along $Q_i^\theta(s)$, the interpolated velocity $v_i^\theta(s) := \dot{Q}_i^\theta(s) = (1 - \theta)v(\overline{P}_i(s)) + \theta v(P_i(s))$ satisfies $|v_i^\theta(s)| \le v_*' < 1$. Hence at every $y \in \{2 r_N \le |y| \le t\}$ ($\omega = y/|y|$), the retarded cone Jacobian matrix
  $$M_i^\theta(y) := \frac{\partial}{\partial y}\Bigl(y + Q_i^\theta(t - |y|)\Bigr) = I_3 - v_i^\theta(t - |y|) \otimes \omega$$
  is uniformly invertible with explicit Sherman–Morrison inverse $(M_i^\theta(y))^{-1} = I_3 + \frac{v_i^\theta(t - |y|) \otimes \omega}{1 - v_i^\theta(t - |y|)\cdot\omega}$ ($\|(M_i^\theta(y))^{-1}\|_{\mathrm{op}} \le \frac{2}{1 - v_*'}$), and the chain rule gives $\nabla_w\chi^N\bigl(x - y - Q_i^\theta(t - |y|)\bigr) = -(M_i^\theta(y))^{-\top}\nabla_y\bigl[\chi^N(x - y - Q_i^\theta(t - |y|))\bigr]$. By the fundamental theorem of calculus in $\theta \in [0, 1]$,
  $$\Delta_{i, 1}^{\mathrm{pos}}\Big|_{\{2 r_N < |y| < t\}} = \int_0^1 d\theta \int_{2 r_N < |y| < t} \sum_{k=1}^3 \partial_{y_k}\Bigl[\chi^N\bigl(x - y - Q_i^\theta(t - |y|)\bigr)\Bigr]\,V_{i, k}^\theta(y)\,\frac{\mathbf{a}_{E, 1}(\omega, \overline{P}_i(t - |y|))}{4\pi |y|^2}\,dy,$$
  where $V_i^\theta(y) := (M_i^\theta(y))^{-1}\delta Q_i(t - |y|) = \delta Q_i(t - |y|) + \frac{\omega \cdot \delta Q_i(t - |y|)}{1 - v_i^\theta(t - |y|)\cdot\omega} v_i^\theta(t - |y|)$. Because $\chi^N \in C^1_c(\mathbb{R}^3)$ (Lemma 1.1(2)), $Q_i, \overline{Q}_i \in C^2([0, t])$, $P_i, \overline{P}_i \in C^1([0, t])$, and $|y| \ge 2 r_N > 0$, all integrand factors are classically $C^1$ on the closed shell $\{2 r_N \le |y| \le t\}$, and Gauss–Green integration by parts in $y$ yields three pieces:
  1. **Outer sphere $\{|y| = t\}$ ($s = t - |y| = 0$, initial-time boundary):** Because $\delta Q_i(0) = Q_i(0) - \overline{Q}_i(0) = q_i^0 - q_i^0 = 0$, we have $V_i^\theta(y) \equiv 0$ on $\{|y| = t\}$, so **the $\{|y| = t\}$ boundary integral vanishes identically**.
  2. **Inner sphere $\{|y| = 2 r_N\}$:** Here $|V_i^\theta(y)| \le \frac{2}{1 - v_*'}|\delta Q_i(t - 2 r_N)|$ and $(4\pi|y|^2)^{-1} = (16\pi r_N^2)^{-1}$ cancels the surface area $16\pi r_N^2$ of $\{|y| = 2 r_N\}$; summing $\frac{1}{N}\sum_{i=1}^N \chi^N(x - y - Q_i^\theta(t - 2 r_N)) \le C_{\mathrm{occ}}'$ bounds the inner boundary term by $C\sup_{0 \le s \le t}\max_j |\delta Q_j(s)|$.
  3. **Interior divergence $-\partial_{y_k}\bigl[V_{i, k}^\theta(y)\frac{\mathbf{a}_{E, 1}(\omega, \overline{P}_i(t - |y|))}{4\pi|y|^2}\bigr]$ on $\{2 r_N < |y| < t\}$:** By the product rule and $\nabla_y(t - |y|) = -\omega$, $\nabla_y \omega = |y|^{-1}(I_3 - \omega \otimes \omega)$, this divergence splits into four terms:
     - *(3a)* Derivatives hitting $|y|^{-2}$ and $\omega$ (at fixed $t - |y|$) are bounded by $C|y|^{-3}|\delta Q_i(t - |y|)|$. Summing $\frac{1}{N}\sum_i \chi^N(x - y - Q_i^\theta(t - |y|)) \le C_{\mathrm{occ}}'$ and integrating $dy = \tau^2\,d\tau\,d\sigma(\omega)$ over $\tau \in (2 r_N, t)$ gives
       $$C\int_{2 r_N}^t \frac{\max_j |\delta Q_j(t - \tau)|}{\tau}\,d\tau \le C\log\Bigl(\frac{T}{2 r_N}\Bigr)\sup_{0 \le s \le t}\max_{1 \le j \le N}\bigl|\delta Q_j(s)\bigr| \le C'\log\bigl(r_N^{-1}\bigr)\sup_{0 \le s \le t}\max_{1 \le j \le N}\bigl|\delta Q_j(s)\bigr|.$$
     - *(3b)* Differentiating $\delta Q_i(t - |y|)$ produces $-\omega_k\bigl(v(P_i(s)) - v(\overline{P}_i(s))\bigr)|_{s = t - |y|}$ (bounded by $|\delta P_i(t - |y|)|$ by Lemma 2.1) multiplied by $O(|y|^{-2})$, which after summing $\frac{1}{N}\sum_i \chi^N \le C_{\mathrm{occ}}'$ and integrating $\tau^2\,d\tau$ yields $C\int_0^t \max_j |\delta P_j(s)|\,ds$.
     - *(3c)* Differentiating $\overline{P}_i(t - |y|)$ produces $-\omega_k \dot{\overline{P}}_i(t - |y|)$ ($|\dot{\overline{P}}_i(s)| \le C M_*$) multiplied by $O(|y|^{-2})|\delta Q_i(t - |y|)|$, integrating to $C\int_0^t \max_j |\delta Q_j(s)|\,ds \le C T \sup_{0 \le s \le t}\max_j |\delta Q_j(s)|$.
     - *(3d)* Differentiating $v_i^\theta(t - |y|)$ inside $(M_i^\theta(y))^{-1}$ produces $|\dot{v}_i^\theta(s)|\,|\delta Q_i(s)|\,O(|y|^{-2})|_{s = t - |y|}$. Using $|\dot{v}_i^\theta(s)| \le |\dot{\overline{P}}_i(s)| + |\dot{P}_i(s)|$, the Lorentz force difference bound (from $|Q_i(s)|, |\overline{Q}_i(s)| \le \overline{r} - 1$, $\|\chi^N\|_{L^1} = 1$, and $\|\nabla_x(\chi^N * E^{\mu^N}, \chi^N * B^{\mu^N})\|_{L^\infty} \le C M_*$)
       $$\bigl|\dot{P}_i(s) - \dot{\overline{P}}_i(s)\bigr| \le \bigl\|(E^N - E^{\mu^N})(s)\bigr\|_{L^\infty(B(0, \overline{r}))} + \bigl\|(B^N - B^{\mu^N})(s)\bigr\|_{L^\infty(B(0, \overline{r}))} + C M_*\bigl(|\delta Q_i(s)| + |\delta P_i(s)|\bigr),$$
       and $|\delta Q_i(s)| \le r_N \le 1$, we have $|\dot{v}_i^\theta(s)|\,|\delta Q_i(s)| \le C|\delta Q_i(s)| + C|\delta P_i(s)| + \|(E^N - E^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))} + \|(B^N - B^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))}$, which against $|y|^{-2}\tau^2\,d\tau = d\tau$ integrates to $C T \sup_{0 \le s \le t}\max_j |\delta Q_j(s)| + C\int_0^t \bigl(\max_j |\delta P_j(s)| + \|(E^N - E^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))} + \|(B^N - B^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))}\bigr)\,ds$.

**Part 4 (Acceleration terms $\frac{1}{N}\sum_{i=1}^N (\Delta_{i, 2}^{\mathrm{force}} + \Delta_{i, 2}^{\mathrm{pos}})$).**
- *Force and momentum difference in acceleration ($\Delta_{i, 2}^{\mathrm{force}}$):* On $|p|, |\bar{p}| \le P_* + 1$ with $|\dot{\overline{P}}_i(s)| \le C M_*$, linearity of $F \mapsto \mathbf{a}_{E, 2}(\omega, p)[F]$ and smoothness in $p$ give $|\mathbf{a}_{E, 2}(\omega, P_i(s))[\dot{P}_i(s)] - \mathbf{a}_{E, 2}(\omega, \overline{P}_i(s))[\dot{\overline{P}}_i(s)]| \le C(|\dot{P}_i(s) - \dot{\overline{P}}_i(s)| + M_*|\delta P_i(s)|)$. Summing $\frac{1}{N}\sum_i \chi^N(x - y - Q_i(t - |y|)) \le C_{\mathrm{occ}}'$, substituting the bound for $|\dot{P}_i(s) - \dot{\overline{P}}_i(s)|$, and integrating $\frac{dy}{4\pi|y|} = \frac{\tau}{4\pi}\,d\sigma(\omega)\,d\tau$ ($\tau \le T$) yields $C T \int_0^t \bigl(\|(E^N - E^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))} + \|(B^N - B^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))} + \max_j |\delta Q_j(s)| + \max_j |\delta P_j(s)|\bigr)\,ds$.
- *Retarded position difference in acceleration ($\Delta_{i, 2}^{\mathrm{pos}}$):* Note that $s \mapsto \dot{\overline{P}}_i(s) = (\chi^N * E^{\mu^N})(s, \overline{Q}_i(s)) + v(\overline{P}_i(s))\times(\chi^N * B^{\mu^N})(s, \overline{Q}_i(s))$ is $C^1([0, T])$ with $|\frac{d}{ds}\dot{\overline{P}}_i(s)| \le C(M_*)$ uniformly in $N$ (since $\|(\partial_t E^{\mu^N}, \partial_t B^{\mu^N})\|_{L^\infty} + \|(\nabla_x E^{\mu^N}, \nabla_x B^{\mu^N})\|_{L^\infty} \le C M_*$). Applying the exact same split at $\rho_{\mathrm{cut}} = \min(t, 2 r_N)$ and Gauss–Green integration by parts in $y$ via $V_i^\theta(y) = (M_i^\theta(y))^{-1}\delta Q_i(t - |y|)$ on $\{2 r_N < |y| < t\}$ with $(4\pi|y|)^{-1}$ in place of $(4\pi|y|^2)^{-1}$: the near ball $\{|y| \le \rho_{\mathrm{cut}}\}$ gives $C r_N^{-1}\int_0^{\rho_{\mathrm{cut}}} \tau\max_j|\delta Q_j|\,d\tau \le C r_N\sup_{s \le t}\max_j|\delta Q_j(s)|$; the outer sphere $\{|y| = t\}$ vanishes identically since $\delta Q_i(0) = 0$; the inner sphere $\{|y| = 2 r_N\}$ gives $C r_N\sup_{s \le t}\max_j|\delta Q_j(s)|$; and the interior divergence on $\{2 r_N < |y| < t\}$ has kernel weight $O(|y|^{-2})|\delta Q_i| + O(|y|^{-1})(|\delta P_i| + |\delta Q_i| + |\dot{v}_i^\theta|\,|\delta Q_i|)$, which against $\tau^2\,d\tau$ is nonsingular (producing no $\log(r_N^{-1})$ factor) and bounded by $C(1 + T^2)\sup_{0 \le s \le t}\max_j |\delta Q_j(s)| + C T \int_0^t \bigl(\max_j |\delta P_j(s)| + \|(E^N - E^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))} + \|(B^N - B^{\mu^N})(s)\|_{L^\infty(B(0, \overline{r}))}\bigr)\,ds$.

Combining Parts 1–4 (and absorbing $1 + T + T^2 \le C \log(r_N^{-1})$ since $\log(r_N^{-1}) = \gamma\log N \ge \gamma\log 3 > 0$) proves (4.37). $\square$

With $\lambda(N) = \sqrt{\log N}$ in $J_s^N(Z_0)$ (4.4), the $\log(r_N^{-1}) = \gamma \log N$ factor in (4.37) satisfies
$$\log\bigl(r_N^{-1}\bigr)\sup_{0 \le s \le t}\max_{1 \le i \le N}\bigl|Q_i(s) - \overline{Q}_i(s)\bigr| = \gamma\sqrt{\log N}\,\sup_{0 \le s \le t}\Bigl(\lambda(N)\max_{1 \le i \le N}\bigl|Q_i(s) - \overline{Q}_i(s)\bigr|\Bigr) \le \gamma\sqrt{\log N}\sup_{0 \le s \le t} J_s^N(Z_0). \tag{4.38}$$

---

### Proof of Theorem 3

**Parts (a)–(c) (Sub-critical convergence for $\gamma \in (0, \frac{1}{3})$).** Let $Z_0 \in \mathcal{G}_N$ and define on $[0, \tau_N(Z_0)]$ the continuous non-negative field error envelope
$$\mathcal{E}_t^N := \sup_{0 \le s \le t}\Bigl(\bigl\|(E^N - E^{\mu^N})(s)\bigr\|_{L^\infty(B(0, \overline{r}))} + \bigl\|(B^N - B^{\mu^N})(s)\bigr\|_{L^\infty(B(0, \overline{r}))}\Bigr).$$
Combining Lemma 4.5 (4.36) and Lemma 4.6 (4.37)–(4.38) via $|E^N - E^{\mu^N}| \le |E^N - E^{\overline{Z}}| + |E^{\overline{Z}} - E^{\mu^N}|$ (noting $\int_0^t \max_i |P_i(s) - \overline{P}_i(s)|\,ds \le T\sup_{0 \le s \le t} J_s^N(Z_0)$), we obtain for every $t \in [0, \tau_N(Z_0)]$:
$$\mathcal{E}_t^N \le 2 N^{-\frac{1}{2}(1 - \gamma) + \delta_0} + C_6\sqrt{\log N}\Bigl(\sup_{0 \le s \le t} J_s^N(Z_0)\Bigr) + C_5 \int_0^t \mathcal{E}_s^N\,ds. \tag{4.39}$$
Applying Grönwall's inequality in $t$ to (4.39) eliminates $\int_0^t \mathcal{E}_s^N\,ds$ with the $\log N$-independent factor $e^{C_5 T}$:
$$\mathcal{E}_t^N \le e^{C_5 T}\Bigl(2 N^{-\frac{1}{2}(1 - \gamma) + \delta_0} + C_6\sqrt{\log N}\sup_{0 \le s \le t} J_s^N(Z_0)\Bigr) \qquad \forall t \in [0, \tau_N(Z_0)]. \tag{4.40}$$

Now differentiate the trajectory differences $Q_i(s) - \overline{Q}_i(s)$ and $P_i(s) - \overline{P}_i(s)$ for $s \in [0, t]$ ($t \le \tau_N(Z_0)$):
- $\bigl|\frac{d}{ds}(Q_i(s) - \overline{Q}_i(s))\bigr| = \bigl|v(P_i(s)) - v(\overline{P}_i(s))\bigr| \le |P_i(s) - \overline{P}_i(s)| \le J_s^N(Z_0)$, so multiplying by $\lambda(N) = \sqrt{\log N}$ gives
  $$\lambda(N)\bigl|Q_i(t) - \overline{Q}_i(t)\bigr| \le \sqrt{\log N}\int_0^t J_s^N(Z_0)\,ds. \tag{4.41}$$
- For momentum, since $\|\chi^N * (E^N - E^{\mu^N})\|_{L^\infty(B(0, \overline{r}-1))} \le \|E^N - E^{\mu^N}\|_{L^\infty(B(0, \overline{r}))}$ (by $\|\chi^N\|_{L^1} = 1$, with $|Q_i(s)|, |\overline{Q}_i(s)| \le \overline{r} - 1$) and $\|\nabla_x(\chi^N * E^{\mu^N}, \chi^N * B^{\mu^N})\|_{L^\infty} \le C M_*$,
  $$\Bigl|\frac{d}{ds}\bigl(P_i(s) - \overline{P}_i(s)\bigr)\Bigr| \le \mathcal{E}_s^N + C_7\bigl(|Q_i(s) - \overline{Q}_i(s)| + |P_i(s) - \overline{P}_i(s)|\bigr) \le \mathcal{E}_s^N + C_7 J_s^N(Z_0). \tag{4.42}$$

Set $\overline{J}_t^N := \sup_{0 \le s \le t} J_s^N(Z_0)$ ($\overline{J}_0^N = N^{-1}$). Integrating (4.42) over $[0, s]$, substituting (4.40) into $\int_0^t \mathcal{E}_s^N\,ds$, and adding (4.41) yields for all $t \in [0, \tau_N(Z_0)]$:
$$\overline{J}_t^N \le N^{-1} + 2 T e^{C_5 T} N^{-\frac{1}{2}(1 - \gamma) + \delta_0} + C_8\sqrt{\log N}\int_0^t \overline{J}_s^N\,ds. \tag{4.43}$$
Because $\lambda(N) = \sqrt{\log N}$ balances the $\log(r_N^{-1})$ Coulomb factor against $\dot{Q}_i - \dot{\overline{Q}}_i$, the differential growth rate in (4.43) is $C_8\sqrt{\log N}$. Applying Grönwall's inequality to (4.43) gives, for every $t \in [0, \tau_N(Z_0)]$,
$$\overline{J}_t^N \le \exp\bigl(C_8 T\sqrt{\log N}\bigr)\Bigl(N^{-1} + 2 T e^{C_5 T} N^{-\frac{1}{2}(1 - \gamma) + \delta_0}\Bigr) \le C_9 \exp\bigl(C_8 T\sqrt{\log N}\bigr)\,N^{-\frac{1}{2}(1 - \gamma) + \delta_0}. \tag{4.44}$$
Since $\exp(C_8 T\sqrt{\log N}) = N^{o(1)}$ and $\frac{1}{2}(1 - \gamma) - \delta_0 - \gamma = \frac{1}{2}(1 - 3\gamma) - \delta_0 > 0$, for all $N \ge N_3$ we have $\overline{J}_{\tau_N(Z_0)}^N \le \frac{1}{2} N^{-\gamma} = \frac{1}{2} r_N < r_N$. By continuity of $t \mapsto J_t^N(Z_0)$ and definition (4.5) of $\tau_N(Z_0)$, $\tau_N(Z_0) = T$ for every $Z_0 \in \mathcal{G}_N$.

Substituting $\tau_N(Z_0) = T$ and (4.44) back into (4.40) proves that on $\mathcal{G}_N$, for every $\delta \in (0, \frac{1}{2}(1 - 3\gamma))$ (absorbing $\exp(C_8 T\sqrt{\log N})\sqrt{\log N} \le C N^{\delta - \delta_0}$):
$$\sup_{t \in [0, T]} J_t^N(Z_0) \le C N^{-\frac{1}{2}(1 - \gamma) + \delta}, \qquad \sup_{t \in [0, T]}\mathcal{E}_t^N \le C N^{-\frac{1}{2}(1 - \gamma) + \delta}. \tag{4.45}$$

From (4.45), we immediately read off all three convergence statements in (1.9a)–(1.9b):
1. **Uniform trajectory coupling in $W_\infty$:** Coupling particle $i$ of $\mu_t^N[Z_0]$ to particle $i$ of $\overline{\mu}_t^N[Z_0]$ yields $\sup_{t \in [0, T]} W_\infty(\mu_t^N[Z_0], \overline{\mu}_t^N[Z_0]) \le \sup_{t \in [0, T]} J_t^N(Z_0) \le C N^{-\frac{1}{2}(1 - \gamma) + \delta}$.
2. **Macroscopic electromagnetic fields and $W^{1,\infty}$ observables against the unregularized PDE $(f, E, B)$:** Since $\|\chi^N * (E^N - E^{\mu^N})(t)\|_{L^\infty(B_{R_T})} \le \|(E^N - E^{\mu^N})(t)\|_{L^\infty(B(0, \overline{r}))}$, combining (4.45) with Theorem 2 (4.2) gives
   $$\sup_{t \in [0, T]}\Bigl(\bigl\|\mathcal{E}^N(t) - E(t)\bigr\|_{L^\infty(B_{R_T})} + \bigl\|\mathcal{B}^N(t) - B(t)\bigr\|_{L^\infty(B_{R_T})}\Bigr) \le C\Bigl(N^{-\frac{1}{2}(1 - \gamma) + \delta} + N^{-2\gamma}\Bigr), \tag{4.46}$$
   which balances at $\frac{1}{2}(1 - \gamma) = 2\gamma \iff \gamma = \frac{1}{5} \in (0, \frac{1}{3})$ with rate $O(N^{-2/5 + o(1)})$. Likewise, for any fixed $\varphi \in W^{1,\infty}(\mathbb{R}^6)$ with $\|\varphi\|_{W^{1,\infty}} \le 1$, Hoeffding's inequality on an $N^{-1}$-time net of $[0, T]$ gives $\sup_{t \in [0, T]}|\int \varphi\,d\overline{\mu}_t^N - \int \varphi f^N(t)\,dz| \le N^{-1/2 + \delta}$ with probability $\ge 1 - C\exp(-c N^{2\delta})$, while $|\int \varphi\,d\mu_t^N - \int \varphi\,d\overline{\mu}_t^N| \le W_1(\mu_t^N, \overline{\mu}_t^N) \le C N^{-\frac{1}{2}(1 - \gamma) + \delta}$ and $|\int \varphi f^N(t) - \int \varphi f(t)| \le W_1(f^N(t), f(t)) \le C_0 N^{-2\gamma}$.
3. **Self-contained $6\mathrm{D}$ dyadic-tree bound for $W_p(\mu_t^N[Z_0], f(t))$ ($p \in [1, 2]$):** Partition $[-R_*, R_*]^6$ ($R_* := \max(\overline{r}, P_*)$) recursively into $2^{6\ell}$ dyadic cubes $\{Q_{\ell, \alpha}\}$ of side $2 R_* 2^{-\ell}$ for levels $\ell = 0, 1, \dots, L$, where $L := \lfloor \frac{1 - 2\delta}{6}\log_2 N\rfloor$ ($2^{6L} \le N^{1 - 2\delta}$). At each discrete time $t_m \in ([0, T] \cap N^{-1}\mathbb{Z}) \cup \{T\}$ and each cube $Q_{\ell, \alpha}$ ($\sum_{\ell=0}^L 2^{6\ell} \le 2 N$ cubes in total), Bernstein's inequality ensures that with probability $\ge 1 - C\exp(-c N^{2\delta})$, $|\overline{\mu}_{t_m}^N(Q_{\ell, \alpha}) - \int_{Q_{\ell, \alpha}} f^N(t_m)| \le \sqrt{4 p_{\ell, \alpha} N^{-1 + 2\delta}} + 4 N^{-1 + 2\delta}$ where $p_{\ell, \alpha} := \int_{Q_{\ell, \alpha}} f^N(t_m)$. Matching maximally within leaf cubes at level $L$ (squared displacement $\le 24 R_*^2 2^{-2L}$) and routing excess mass across parent cubes at level $\ell$ (squared displacement $\le 24 R_*^2 2^{-2\ell}$, total unmatched mass $\sum_{\beta=1}^{2^{6(\ell+1)}} |\hat{p}_{\ell+1, \beta} - p_{\ell+1, \beta}| \le 20 \cdot 2^{3\ell} N^{-\frac{1}{2} + \delta}$ by Cauchy–Schwarz) yields
   $$W_2^2\bigl(\overline{\mu}_{t_m}^N, f^N(t_m)\bigr) \le 24 R_*^2 2^{-2L} + 480 R_*^2 N^{-\frac{1}{2} + \delta}\sum_{\ell=0}^{L-1} 2^\ell \le C R_*^2 N^{-\frac{1}{3} + \frac{2}{3}\delta}.$$
   Bridging $|t - t_m| \le N^{-1}$ via uniform boundedness of phase-space velocities $|\dot{\overline{Z}}_i| \le 1 + A_*$ gives $\sup_{t \in [0, T]} W_2(\overline{\mu}_t^N, f^N(t)) \le C N^{-1/6 + \delta}$ on an event (intersected into $\mathcal{G}_N$) of probability $\ge 1 - C\exp(-c N^\eta)$. By the triangle inequality $W_p(\mu_t^N, f(t)) \le W_\infty(\mu_t^N, \overline{\mu}_t^N) + W_2(\overline{\mu}_t^N, f^N(t)) + W_\infty(f^N(t), f(t))$ for $p \in [1, 2]$, (1.9a) follows immediately.

**Part (d) (Deterministic self-density blowup for $\gamma > \frac{1}{3}$).** Since $\chi(y) \ge 0$ for all $y \in \mathbb{R}^3$ and $\chi(0) > 0$ ($\chi(0) = \frac{105}{32\pi}$ for the quartic profile (1.2)), evaluating the empirical smeared charge density $\rho_{r_N}[\mu_t^N[Z]](x) = \frac{1}{N}\sum_{i=1}^N r_N^{-3}\chi\bigl(\frac{x - Q_i(t)}{r_N}\bigr)$ at $x = Q_1(t)$ and dropping the non-negative terms $i = 2, \dots, N$ yields, for every configuration $Z \in \mathbb{R}^{6N}$ and every $t \ge 0$:
$$\bigl\|\rho_{r_N}[\mu_t^N[Z]]\bigr\|_{L^\infty(\mathbb{R}^3)} \ge \rho_{r_N}[\mu_t^N[Z]]\bigl(Q_1(t)\bigr) = \frac{\chi(0)}{N r_N^3} + \frac{1}{N r_N^3}\sum_{i=2}^N \chi\Bigl(\frac{Q_1(t) - Q_i(t)}{r_N}\Bigr) \ge \frac{\chi(0)}{N r_N^3} = \chi(0)\,N^{3\gamma - 1}.$$
For every $\gamma > \frac{1}{3}$, $3\gamma - 1 > 0$, so $\chi(0) N^{3\gamma - 1} \to +\infty$ as $N \to \infty$ deterministically across all trajectories and all times $t \ge 0$. $\square$

---

## 5. Summary of Quantitative Regimes and Open Critical/Super-Critical Problem

| Cutoff Regime $\varepsilon = r_N = N^{-\gamma}$ | Empirical Density $\|\rho_{r_N}[\mu_t^N]\|_{L^\infty}$ | Trajectory Coupling $W_\infty(\mu_t^N, \overline{\mu}_t^N)$ | Field Error $\|\mathcal{E}^N - E\|_{L^\infty} + \|\mathcal{B}^N - B\|_{L^\infty}$ | Empirical $W_2(\mu_t^N, f)$ in $\mathbb{R}^6$ | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Fixed $\varepsilon > 0$ ($N \to \infty$, then $\varepsilon \to 0$) | $O(1)$ | $O(e^{\Gamma_{\varepsilon, M} T} N^{-1/2})$ ($L^2$ coupling) | $O(\varepsilon^2)$ as $\varepsilon \to 0$ (sharp) | $O(N^{-1/6} + \varepsilon^2)$ | Proved (Theorems 1 & 2; Theorem 1 machine-verified in Lean 4.35.0) |
| Lazarovici (2016) Entry Point $0 < \gamma < \frac{1}{12}$ | $O(1)$ w.h.p. | $O(N^{-\beta})$ | $O(N^{-\beta})$ (to $E^{\mu^N}$) | $o(1)$ | Prior state of the art (`arXiv:1602.07251`) |
| Full sub-critical regime $0 < \gamma < \frac{1}{3}$ | $O(1)$ w.h.p. | $O(N^{-\frac{1}{2}(1 - \gamma) + o(1)})$ | $O(N^{-\min(\frac{1}{2}(1 - \gamma),\, 2\gamma) + o(1)})$ ($O(N^{-2/5 + o(1)})$ at $\gamma = \frac{1}{5}$) | $O(N^{-\min(\frac{1}{6},\, 2\gamma) + o(1)})$ ($O(N^{-1/6 + o(1)})$ for $\gamma \in [\frac{1}{12}, \frac{1}{3})$) | Proved (Theorem 3(a)–(c)) |
| Super-critical regime $\gamma > \frac{1}{3}$ (and point charges $r_N = 0$) | $\ge \chi(0) N^{3\gamma - 1} \to +\infty$ deterministically | Open for relativistic Maxwell | Open | Open | Sharp density barrier proved (Theorem 3(d)); $\gamma \ge \frac{1}{3}$ and $r_N = 0$ remain open |
