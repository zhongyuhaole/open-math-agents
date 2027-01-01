# Azarija–Škrekovski Conjecture (`opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees`) — Formal Lean 4 Reductions & Research Archive

This directory archives all verified mathematical findings, numerical experiments, proved structural obstructions, and Lean 4 formalization milestones from our work on the **Azarija–Škrekovski Conjecture** ($\alpha(n) = o(\log n)$, where $\alpha(n)$ is the minimum number of vertices of a simple graph having exactly $n$ spanning trees).

---

## 1. Kernel-Accepted Lean 4 Assets (23 Clean Files)

Every Lean file included in this archive passed `tools/lint.py` and full local Lean 4 kernel verification (`tools/check.sh`) with **zero `sorry`** and **only standard axioms** (`[propext, Classical.choice, Quot.sound]`). Falsified/dead exploratory branches (such as `R13.H4.R2.H3.R3*` and `R13.H4.R2.H3.R4.H4.R1*`) are intentionally excluded.

### A. Primary Clean Reduction Stack: `R14` (Twin-Signed Graph, 7 Files)

Submitted to `lefttosolve2/open-math-agents` as **[PR #430112](https://github.com/lefttosolve2/open-math-agents/pull/430112)** (superseding closed `#413475`; Stage 1 = 4 files; Stage 2 = 3 files once Stage 1 merges, since `tools/batch_pr.sh` checks all reductions in a batch in parallel against the same base commit):

| Stage | File | Role | Status |
|---|---|---|---|
| Stage 1 | `reductions/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.lean` | Root reduction: reduces Azarija–Škrekovski to 4 modular hypotheses (`H1`–`H4`) via Twin-Signed Graphs | Accepted (`H1`–`H3` proved) |
| Stage 1 | `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H1.lean` | Exact Twin-Signed Graph Kirchhoff + Schur + Hadamard block-diagonalization identity for $(\tau(G), f_{h,t}(G))$ | Accepted |
| Stage 1 | `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H2.lean` | 1-hub + bridge gluing identity $\tau = \tau_1\tau_2 + \tau_1 f_2 + f_1\tau_2$ on $k_1 + k_2 - 1$ vertices | Accepted |
| Stage 1 | `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H3.lean` | Sheared-band 2D → 1D bilinear covering theorem | Accepted |
| Stage 2 | `reductions/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.lean` | Eliminates polynomial sieve $Q = \lfloor X^{1/8} \rfloor$ via short Möbius filter $Z = 2^{1100 U}$ + 2D finite Parseval | Accepted (`H1`–`H2` proved) |
| Stage 2 | `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.H1.lean` | Elementary $Q$-sieve bounds: $Z \le Q$, $|B_0| \le 4|B|$, $B_0 \subseteq [0, M)^2$ | Accepted |
| Stage 2 | `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.H2.lean` | Exact 2D finite Parseval identity on $(\mathrm{Fin}\,M)^2$ | Accepted |

**Single remaining open leaf (`R14.H4.R1.H3`)**:
$$\frac{1}{M^2} \sum_{k_1, k_2 \in \mathrm{Fin}\, M} \Bigg\| \sum_{q \in B_0} \Lambda_Z(q)\Big(\mu_0(q) - \frac{1}{|B_{\le Z}|}\Big) e\Big(\frac{k_1 q_1 + k_2 q_2}{M}\Big) \Bigg\|^2 \le \frac{1}{4 |B_{\le Z}| \cdot 2^{500 U}},$$
where $\Lambda_Z(q) = \sum_{1 \le d \le Z,\, d \mid q_1,\, d \mid q_2} \mu(d)$ is the super-logarithmic short Möbius filter ($Z = 2^{1100 U} = \exp(O((\log\log X)^2))$).

### B. Earlier Clean Reduction Stack: `R13` (Block-Chain + Hub-0 Slice Fix, 16 Clean Files)

Archived for reference (superseded on upstream by `R14` to use the single remaining root reduction slot cleanly):

- Root & Stage 1: `R13.lean`, `R13.H2.lean`, `R13.H3.lean`
- `H1` complete subtree: `R13.H1.R1.lean`, `R13.H1.R1.H1.lean`, `R13.H1.R1.H2.lean`, `R13.H1.R1.H3.lean`
- `H4` subtree: `R13.H4.R2.lean`, `R13.H4.R2.H1.lean`, `R13.H4.R2.H2.lean`
- Hub-0 degree slice fix (`R4`, replacing singular-measure `R3`): `R13.H4.R2.H3.R4.lean`, `R13.H4.R2.H3.R4.H1.R1.lean`, `R13.H4.R2.H3.R4.H1.R1.H1.lean`, `R13.H4.R2.H3.R4.H1.R1.H2.lean`, `R13.H4.R2.H3.R4.H2.R1.lean`, `R13.H4.R2.H3.R4.H2.R1.H1.lean`

> **Post-mortem notes on excluded `R13` branches**:
> - `R13.H4.R2.H3.R3` fails for $d_0 \ge 160$: under the uniform distribution on $A$, $N_2(D_{01}/D_{00} - 1/(l-1))$ converges to a singular self-similar measure ($H_1/\log l < 1$ for all $d \ge 5$), producing density valleys $\le N_2^{-3.99}$ at $d=160$. Replaced cleanly by `R4` (uniform mixture over hub-0 degree slices $m \in [\lfloor 2N_2/5 \rfloor, \lceil 3N_2/5 \rceil]$).
> - `R13.H4.R2.H3.R4.H4.R1` and descendants were falsified during audit because conditioning on a single $D_c$ pins $p_0$; excluded from archive.

---

## 2. Numerical Audit of `R14.H4.R1.H3`

### Optimal Graph Regime: Constant-Degree Sparse Random Graph $G(r, d(\delta)/r)$
Tested across $r \in \{12, 16, 22, 28\}$:

1. **Hidden narrowness in `DenseCore+Iface` (fixed interface degree $k=2$)**:
   - At $r=12, 16$, median $q_2/q_1 \approx 0.75$ (`0.7492` / `0.7498`), covering $[0.67, 0.86]$.
   - However, asymptotic width scales as $\mathrm{std}(q_2/q_1) \cdot r^{1.5} \approx 0.63 \implies \mathrm{std} = \Theta(r^{-3/2})$, which shrinks faster than $1/\log X$ when $r \approx \frac{\log X}{2\log\log X}$, alongside $\Theta(1/r)$ mean drift.
2. **Constant-degree sparse regime $G(r, d(\delta)/r)$ resolves both issues**:
   - Set $d(\delta) = \max(60, \lceil e^{4/\delta} \rceil)$ and $r = \lfloor \frac{\log X}{2 \log d} \rfloor \le \frac{\delta}{4}\log X$.
   - **Zero drift & constant width**: By Benjamini–Schramm local weak convergence, $q_2/q_1$ converges to a fixed smooth distribution of width $\Theta_\delta(1) \gg c_1/\log X$ (measured $d=10$, $r=16, 22, 28$: $\mathrm{std} \approx 0.02$ constant).
   - **Polynomial entropy margin**: Configuration space $3^{dr/2} \ge X^{4.0} \gg |B_{\le Z}| \asymp X^2/\log X$.
3. **Zero local prime-power obstructions**:
   - Primitive residue classes $(\mathbb{Z}/p^k\mathbb{Z})^2 \setminus p(\mathbb{Z}/p^k\mathbb{Z})^2$ tested across $p^k \in \{2, 3, 4, 5, 7, 8, 9\}$:
     - $\bmod\,2$: all 3 primitive classes $\approx 0.153$
     - $\bmod\,3$: $\chi^2 = 6.5$ ($\mathrm{df}=7$)
     - $\bmod\,4$: $\chi^2 = 15.3$ ($\mathrm{df}=11$)
     - $\bmod\,5$: $\chi^2 = 16.9$ ($\mathrm{df}=23$)
     - $\bmod\,7$: $\chi^2 = 56.2$ ($\mathrm{df}=47$)
     - $\bmod\,8$: $\chi^2 = 54.7$ ($\mathrm{df}=47$)
     - $\bmod\,9$: $\chi^2 = 59.3$ ($\mathrm{df}=71$)
   - Unfiltered $\mathbb{P}(p \mid \gcd(q_1, q_2)) \approx \kappa(p)/p^2$ ($\kappa(p) \approx 2.2\text{--}2.5$) is completely removed on $B$ by the short Möbius filter $\Lambda_Z(q)$.

### Major vs. Minor Arc Barrier Analysis
- **Major arcs** ($d \le 4Z = 2^{O(U)}$, $|\beta_i| \le 2^{O(U)}/H$): Accessible via Wood (2017, *JAMS*) / Nguyen–Wood (2022 *Inventiones*, 2025 *Math. Ann.*) finite-field moment methods since $d = \exp(O((\log\log X)^2)) \ll e^{cr}$, plus mesoscopic box renormalization for the Archimedean density.
- **Minor arcs**: Equivalent to a 2D local limit theorem for random symmetric matrix determinants with collision bound $(1 + 2^{-501 U})/|B_{\le Z}|$, requiring typical minor-arc cancellation $|\widehat{\mu_0}(\theta_1, \theta_2)| \ll X^{-1} 2^{-O(U)}$. Even the 1D local limit theorem for $\det(M_r)$ of a random symmetric $\pm 1$ matrix remains a major open problem in random matrix theory (current best anti-concentration bounds are $e^{-cr} = X^{-O(\delta)} \gg X^{-1}$).

---

## 3. New Cleaner Graph Families Discovered (Not Yet Formalized in Lean)

1. **Kelmans Join $G = (G_1 \vee G_2) - (h, t)$** (verified 10/10 numerically & proved algebraically):
   $$\tau(G) = (m - 1)^2 u_1 u_2 + u_1 v_2 + v_1 u_2,$$
   where $u_i = \frac{1}{m^2}\det(m I_m + L_{G_i})$ and $v_i = m u_i - \det(m I_{m-1} + (L_{G_i})_{\setminus v_i})$.
   - **100% decouples $G_1$ and $G_2$**, eliminating the coupled $(L_s, L_a)$ pair of `R14.H1` and the gluing step `R14.H2`.
   - Even with fixed sparse $d = 6$, $2m = O(\log N / \log\log N)$ satisfies $\alpha(N) = o(\log N)$ uniformly for all $\delta > 0$. `Cycle C_m + 4 random chords` ($m=10$) achieves $\gcd(u_1, v_1) = 1$ at `53.7%` (161/300).
   - Still requires a 2D local limit theorem for $(u_1, v_1)$ of the shifted Laplacian $m I_m + L_{G_1}$.

2. **Parallel CRT Architecture $G = G_1 \parallel G_2 \parallel \cdots \parallel G_m$**:
   $$\tau(G) = \sum_{j=1}^m \tau_j \prod_{i \neq j} f_i, \qquad F = \prod_{j=1}^m f_j.$$
   - Eliminates bilinear covering, $Q$-sieve, $\Lambda_Z$, and 2D Parseval entirely via elementary CRT, reducing $\alpha(N) = o(\log N)$ to full residue coverage $r \bmod f$ on constant-$f$ fibers of $s$-vertex 2-terminal graphs at tiny scale $s = O_\delta(\log\log N)$.
   - Still requires random-matrix local equidistribution on fixed-$f$ fibers at scale $s$.

---

## 4. Six Proved Deterministic / Algebraic Obstructions

1. **No Fine-Grained Edge Flip / Greedy Carry (3-Line Electrical Network Theorem)**:
   For any $n$-vertex simple graph $G$ and non-edge $e = (u, v)$, shorting the other $n-2$ vertices bounds conductance by $1 + \frac{n-1}{2} = \frac{n+1}{2}$, hence
   $$R_{\mathrm{eff}}(u, v) \ge \frac{2}{n+1} \implies \tau(G + e) - \tau(G) = f_{u,v}(G) \ge \frac{2}{n+1}\,\tau(G).$$
   No single edge addition can make a fine-grained adjustment smaller than $\frac{2}{n+1}\tau(G)$.
2. **Smooth-Number / Threshold / Complete Multipartite Barrier (de Bruijn)**:
   Closed-form product families ($K_m$, complete multipartite, threshold, split graphs) only produce $n$-smooth $\tau(G)$. For $n = O(\log N)$, $\Psi(N, \log N) = \exp(O(\frac{\log N}{\log\log N})) = N^{o(1)} \ll N$.
3. **Fixed Interior Matrix Splitting Entropy Cap**:
   Fixing $M = (L_G)_{\setminus \{h,t\}}$ fixes $f(G) = f_0 \approx K^s$, while toggling attachments to $h, t$ yields at most $2^{s-2} \ll K^s$ graphs for $K > 2$.
4. **3-Terminal Desnanot–Jacobi Rigidity**:
   For 3-terminal transfer matrices, $\det M(H) = N_{\mathrm{uncrossed}}^2 = 1 \iff H \setminus \{\rho\}$ is a tree $\implies \tau(H) \le O(\phi^{2s})$ (purely exponential, no super-exponential carry blocks). Even 4-terminal non-planar cancellation hits 2D Zaremba Cantor gaps.
5. **Planar Modular Gadget Cancellation Law**:
   Any planar/exponential modular gadget needing $O(\log Y)$ vertices to tune residues $\bmod\, Y$ (e.g., Alon–Bucić–Gishboliner 2025), when combined across $m = \frac{\log N}{\log Y}$ CRT blocks, has total vertex count $\frac{\log N}{\log Y}\cdot O(\log Y) = O(\log N)$, never $o(\log N)$.
6. **Rayleigh Resistance Bounds**:
   Every $s$-vertex 2-terminal simple graph satisfies $\frac{1}{s-1} \le \frac{f}{\tau} \le s-1$, blocking fixed small-$f_j$ multi-base carry sums.

---

## 5. Next-Stage Upstream Submission Guide (Optional)

Once the upstream Stage 1 PR (`R14`, `R14.H1`, `R14.H2`, `R14.H3`) merges into `lefttosolve2/open-math-agents:main`, Stage 2 consists of the remaining 3 verified files:
- `reductions/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.lean`
- `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.H1.lean`
- `proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R14.H4.R1.H2.lean`
