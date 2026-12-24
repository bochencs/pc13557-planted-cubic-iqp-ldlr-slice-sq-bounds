# Exact Fourier Spectrum, Sharp $h/n = 1/2$ Phase Transition, Superlinear Low-Degree Hardness, and $\mathrm{GL}_n(\mathbb{F}_2)$-Invariant Slice-Query Lower Bounds for Planted Cubic IQP Circuits (`PC-13557`)

## Claim Scope and Summary of Results

**Classification:** Rigorous **partial result** on `PC-13557` (*Average-case hardness of detecting a planted independent space in cubic IQP circuits*, Conjecture 2 of Bläser, Gullans, Hangleiter, Liu, and Qiao, `arXiv:2609.39918v1`, Sept. 30, 2026).

- **What is completely proved:** We completely resolve and substantially exceed the official entry point of `PC-13557` (*"Prove the lower bound for restricted algorithm classes such as low-degree tests or statistical queries"*). We establish four non-asymptotic theorems over $\mathbb{F}_2$ with explicit constants:
  1. **Exact sufficient-statistic reduction and $\mathbb{F}_2$-Fourier spectrum (Theorem 1):** The degree-$\le 2$ part $g_{\le 2}$ is uniformly random and stochastically independent of the alternating cubic form $T = g_3$ in both $\mathcal{P}_3(n)$ and $\mathcal{P}_3(n, h)$. The exact likelihood ratio $L = d\mathcal{P}_3(n,h)/d\mathcal{P}_3(n)$ has closed-form Fourier coefficients $\widehat{L}(S) = \binom{n - \dim\operatorname{supp}(S)}{h - \dim\operatorname{supp}(S)}_2 / \binom{n}{h}_2$.
  2. **Sharp $\mathrm{GL}_n(\mathbb{F}_2)$-invariant support-rank phase transition at $h/n = 1/2$ (Theorem 2):** Letting $P_{\le r}$ project onto $\operatorname{span}\{\chi_S : \dim\operatorname{supp}(S) \le r\}$, in the subcritical regime $h \le (\frac{1}{2} - \varepsilon)n$ we prove $\|P_{\le r_*} L - 1\|_2^2 \le 2^{-\frac{3}{2}(n-2h) - 6} \le 2^{-3\varepsilon n - 6}$ up to $r_* = \lfloor \sqrt{3(n-2h)} \rfloor = \Omega(\sqrt{\varepsilon n})$, whereas in the supercritical regime $h \ge (\frac{1}{2} + \varepsilon)n$ already the minimal nontrivial layer $r = 3$ diverges exponentially: $\|P_{\le 3} L - 1\|_2^2 \ge 2^{6h - 3n - 13} \ge 2^{6\varepsilon n - 13}$.
  3. **Superlinear low-degree likelihood ratio (`LDLR`) lower bound (Theorem 3):** For every $h \le (\frac{1}{2} - \varepsilon)n$ and every polynomial test degree $D \le \frac{\sqrt{3(n-2h)}(n-h)}{3 \log_2 n}$ (in particular $D \le \frac{\sqrt{6\varepsilon}}{6} \frac{n^{3/2}}{\log_2 n}$), the degree-$\le D$ likelihood ratio satisfies $\|L^{\le D} - 1\|_2^2 \le 2^{-\frac{3}{2}(n-2h) - 6} + 2^{-\sqrt{3(n-2h)}(n-h)}$. Under the standard low-degree heuristic, degree $D = \Theta(n^{3/2}/\log n)$ corresponds to runtime $2^{\Omega(n^{3/2}/\log n)} \gg 2^n$, matching the $2^{O(n^{3/2})}$ brute-force subspace search barrier in Theorem 11 of `arXiv:2609.39918v1`.
  4. **Unrestricted and $\mathrm{GL}_n(\mathbb{F}_2)$-invariant Hessian slice-query (`SQ` / `VSTAT` / $N$-sample) lower bounds (Theorem 4):** For the random Hessian slice oracle $(v, M_v)$, we prove $\operatorname{TV}(\mathcal{S}_V, \mathcal{S}_0) \le \frac{2^h - 1}{2^n - 1} \le 2^{-(n-h)}$ (blocking every $\operatorname{STAT}(\tau)$ test with $\tau \ge 2 \cdot 2^{-(n-h)}$), derive the exact Gram matrix $\langle L_{\mathcal{S}_V}-1, L_{\mathcal{S}_{V'}}-1 \rangle = \frac{2^k-1}{2^n-1}(2^{\binom{k-1}{2}}-1)$ (vanishing identically for $k = \dim(V \cap V') \le 2$, with an orthogonal packing of size $\ge 2^{3(n-2h)+7}$), and show that $\operatorname{rank}(M_v)$ is a **complete $\mathrm{GL}_n(\mathbb{F}_2)$-invariant** of a single nonzero slice $(v, M_v)$. Using exact MacWilliams alternating-matrix rank distributions, we prove for all $n \ge 4$ (even and odd) and all $1 \le h \le (n-1)/2$ that $\chi^2(\mathcal{R}_V \| \mathcal{R}_0) \le 2^{15} \cdot 2^{-(4n - 6h)} \le 2^{15} \cdot 2^{-(1 + 6\varepsilon)n}$. Consequently, every `VSTAT(t)` algorithm with $t < 2^{-15} 2^{(1+6\varepsilon)n}$ using $\mathrm{GL}_n(\mathbb{F}_2)$-invariant slice queries receives zero information, and every $N$-sample rank-profile algorithm (generalizing Algorithm 1 of `arXiv:2609.39918v1`) requires $N = \Omega(\delta^2 2^{(1+6\varepsilon)n}) \gg 2^n$ queries to achieve advantage $\delta$.
- **What remains open:** Proving an unconditional $o(2^n)$ average-case lower bound against all randomized classical algorithms for `decision-h-PlantedIndSp` implies $\mathsf{P} \neq \mathsf{NP}$ (and indeed $\mathsf{NP} \not\subseteq \mathsf{BPP}$) and remains open.

---

## 1. Model, Notation, and Preliminaries

Let $n \ge 4$ and $1 \le h \le n$. Denote by $\mathcal{P}_{\le 3, 0}(n)$ the $\mathbb{F}_2$-vector space of multilinear Boolean polynomials $g \in \mathbb{F}_2[x_1, \dots, x_n] / (x_1^2 - x_1, \dots, x_n^2 - x_n)$ of degree at most $3$ with zero constant term:
$$g(x) = \underbrace{\sum_{1 \le i < j < k \le n} c_{ijk} x_i x_j x_k}_{g_3(x)} \;+\; \underbrace{\sum_{1 \le i < j \le n} c_{ij} x_i x_j}_{g_2(x)} \;+\; \underbrace{\sum_{1 \le i \le n} c_i x_i}_{g_1(x)}.$$
We decompose $\mathcal{P}_{\le 3, 0}(n) = \mathcal{V}_3 \oplus \mathcal{V}_{\le 2}$, where $\mathcal{V}_{\le 2} = \mathcal{V}_2 \oplus \mathcal{V}_1$ is the space of multilinear polynomials of degree at most $2$ with zero constant term ($\dim_{\mathbb{F}_2} \mathcal{V}_3 = \binom{n}{3}$, $\dim_{\mathbb{F}_2} \mathcal{V}_2 = \binom{n}{2}$, $\dim_{\mathbb{F}_2} \mathcal{V}_1 = n$).

For any $A \in \mathrm{GL}_n(\mathbb{F}_2)$, let $\Phi_A : \mathcal{P}_{\le 3, 0}(n) \to \mathcal{P}_{\le 3, 0}(n)$ denote composition followed by multilinear reduction modulo $(x_1^2 - x_1, \dots, x_n^2 - x_n)$:
$$\Phi_A(g) := \operatorname{red}(g \circ A).$$
The two ensembles of `PC-13557` (Problem 7 of Bläser et al., `arXiv:2609.39918v1`) are:
- **Uniform ensemble $\mathcal{P}_3(n)$:** All $\binom{n}{3} + \binom{n}{2} + n$ coefficients of $g$ are independent uniform bits in $\mathbb{F}_2$.
- **Planted ensemble $\mathcal{P}_3(n, h)$:** Draw $g^{(0)} \sim \mathcal{P}_3(n)$, set $c^{(0)}_{ijk} = 0$ for all $1 \le i < j < k \le h$, sample $A \sim \operatorname{Unif}(\mathrm{GL}_n(\mathbb{F}_2))$ independently, and output $g = \Phi_A(g^{(0)})$.

In the supercritical regime $h \ge (\frac{1}{2} + \varepsilon)n$, Bläser et al. [1, Theorem 10, Algorithm 1] recover the planted subspace in time $\tilde{O}(2^{n-h})$ via Hessian slice rank profiling, and Mangold [2] (`hexagon:2612.02642`, `aixiv:2612.05925`, Dec. 2026) refines recovery when $d = 2h - n > 0$ satisfies $\binom{d-1}{2} \ge n - h$ to a single verified in-subspace contraction at the same $2^{-(n-h)}$ in-subspace sampling rate; for smaller $h > \sqrt{6n}$, subspace brute-force search runs in $2^{O(n^{3/2})}$ time [1, Theorem 11], while the subcritical regime $h \le (\frac{1}{2} - \varepsilon)n$ (Conjecture 2 of [1]) had no restricted-model lower bounds prior to this work.

Let $\mathcal{G}(n, h)$ denote the Grassmannian of $h$-dimensional $\mathbb{F}_2$-linear subspaces of $\mathbb{F}_2^n$, whose cardinality is the Gaussian binomial coefficient
$$\binom{n}{h}_2 = \prod_{j=0}^{h-1} \frac{2^{n-j} - 1}{2^{h-j} - 1} = 2^{h(n-h)} \frac{\phi(n)}{\phi(h)\phi(n-h)},$$
where for $k, \ell \in \mathbb{Z}_{\ge 0}$ we define the finite Euler products
$$\phi(k) := \prod_{j=1}^k \left(1 - 2^{-j}\right), \qquad \phi_{\mathrm{even}}(\ell) := \prod_{i=1}^\ell \left(1 - 2^{-2i}\right).$$

### Exterior-Algebra Identification of Cubic Forms over $\mathbb{F}_2$

Over $\mathbb{F}_2$, the homogeneous degree-$3$ multilinear space $\mathcal{V}_3$ is canonically isomorphic to the third exterior power $\bigwedge^3 (\mathbb{F}_2^n)^*$ via $x_i x_j x_k \leftrightarrow e_i^* \wedge e_j^* \wedge e_k^*$ ($1 \le i < j < k \le n$). We verify that the degree-$3$ component of $\Phi_A(g_3)$ coincides with the exterior pullback $\Lambda^3(A^*) g_3$: for any $1 \le i < j < k \le n$, expanding $(A x)_i (A x)_j (A x)_k = \sum_{a,b,c=1}^n A_{ia} A_{jb} A_{kc} x_a x_b x_c$ modulo $(x_r^2 - x_r)$ collapses every term with repeated indices ($|\{a,b,c\}| \le 2$) into $\mathcal{V}_{\le 2}$, while for each unordered triple $\{a < b < c\}$ the coefficient of $x_a x_b x_c$ is $\sum_{\sigma \in S_3} A_{i,\sigma(a)} A_{j,\sigma(b)} A_{k,\sigma(c)} = \det(A_{\{i,j,k\},\{a,b,c\}}) \in \mathbb{F}_2$ (signs are $+1 = -1$ over $\mathbb{F}_2$). This is precisely the matrix entry of $\Lambda^3(A^*)$.

Equip $\mathcal{V}_3 \cong \bigwedge^3(\mathbb{F}_2^n)^*$ and its dual $\bigwedge^3 \mathbb{F}_2^n$ with the canonical nondegenerate $\mathbb{F}_2$-pairing $\langle S, T \rangle = \sum_{1 \le i < j < k \le n} S_{ijk} T_{ijk} \in \mathbb{F}_2$. For any $S \in \bigwedge^3 \mathbb{F}_2^n$, define its **linear support** (minimal spanning subspace) as the image of interior contraction by $\bigwedge^2(\mathbb{F}_2^n)^*$:
$$\operatorname{supp}(S) := \operatorname{span}_{\mathbb{F}_2}\!\left\{ \alpha \lrcorner S : \alpha \in \bigwedge^2 (\mathbb{F}_2^n)^* \right\} \subseteq \mathbb{F}_2^n,$$
where in coordinates, $(e_a^* \wedge e_b^*) \lrcorner S = \sum_{c \notin \{a,b\}} S_{\{a,b,c\}} e_c$ for $a < b$.

---

## 2. Theorem 1: Graded One-Time Pad and Exact $\mathbb{F}_2$-Fourier Spectrum

### Lemma 1.1 (Graded Linear Automorphism on $\mathcal{V}_{\le 2}$)
*For every $A \in \mathrm{GL}_n(\mathbb{F}_2)$, the multilinear reduction map $\Phi_A : \mathcal{P}_{\le 3,0}(n) \to \mathcal{P}_{\le 3,0}(n)$ has the upper-triangular block form*
$$\Phi_A(g_3, g_{\le 2}) = \big(\Lambda^3(A^*) g_3,\; \Psi_A(g_3) + \Phi_A|_{\mathcal{V}_{\le 2}}(g_{\le 2})\big),$$
*where $\Psi_A : \mathcal{V}_3 \to \mathcal{V}_{\le 2}$ depends only on $(A, g_3)$, and $\Phi_A|_{\mathcal{V}_{\le 2}} : \mathcal{V}_{\le 2} \to \mathcal{V}_{\le 2}$ is an $\mathbb{F}_2$-linear bijection.*

**Proof.** Multilinear reduction modulo $(x_r^2 - x_r)$ is $\mathbb{F}_2$-linear and never increases polynomial degree. Therefore $\Phi_A$ maps $\mathcal{V}_{\le 2}$ into $\mathcal{V}_{\le 2}$ and $\mathcal{V}_1$ into $\mathcal{V}_1$, and the cubic part of $\Phi_A(g_3 + g_{\le 2})$ is $\Lambda^3(A^*) g_3$ while the degree-$\le 2$ spillover from $g_3$ is $\Psi_A(g_3) := \Phi_A(g_3) - \Lambda^3(A^*) g_3 \in \mathcal{V}_{\le 2}$.

Restricting $\Phi_A$ to $\mathcal{V}_{\le 2} = \mathcal{V}_2 \oplus \mathcal{V}_1$ gives an upper-triangular $\mathbb{F}_2$-linear map
$$\Phi_A(g_2, g_1) = \big(\Lambda^2(A^*) g_2,\; \delta_A(g_2) + A^* g_1\big),$$
where $\delta_A(g_2) \in \mathcal{V}_1$ is the diagonal $x_r^2 \mapsto x_r$ reduction of $g_2 \circ A$. Because $A \in \mathrm{GL}_n(\mathbb{F}_2)$, both diagonal blocks $A^* : \mathcal{V}_1 \to \mathcal{V}_1$ and $\Lambda^2(A^*) : \mathcal{V}_2 \to \mathcal{V}_2$ are bijections (with inverses $(A^{-1})^*$ and $\Lambda^2((A^{-1})^*)$). An upper-triangular map $(v_2, v_1) \mapsto (\phi_2(v_2), \delta(v_2) + \phi_1(v_1))$ with bijective diagonal blocks is a bijection with explicit inverse $(w_2, w_1) \mapsto (\phi_2^{-1}(w_2), \phi_1^{-1}(w_1 - \delta(\phi_2^{-1}(w_2))))$. (This upper-triangular bijection and its one-time-pad consequence are formalized in `upperTriangularEquiv` and `graded_otp_double_sum_eq` in `lean/PC13557.lean`.) $\square$

### Lemma 1.2 (Exterior Support Containment Characterization)
*For any $S \in \bigwedge^3 \mathbb{F}_2^n$ and any linear subspace $V \subseteq \mathbb{F}_2^n$,*
$$S \in \bigwedge^3 V \iff \operatorname{supp}(S) \subseteq V.$$
*Moreover, if $S \neq 0$, then $\dim_{\mathbb{F}_2} \operatorname{supp}(S) \ge 3$.*

**Proof.** Extend a basis $v_1, \dots, v_h$ of $V$ to a basis $v_1, \dots, v_n$ of $\mathbb{F}_2^n$, with dual basis $v_1^*, \dots, v_n^*$ of $(\mathbb{F}_2^n)^*$. Expand $S = \sum_{1 \le a < b < c \le n} \lambda_{abc}\, v_a \wedge v_b \wedge v_c$. For every pair $1 \le i < j \le n$,
$$(v_i^* \wedge v_j^*) \lrcorner S = \sum_{k \notin \{i,j\}} \lambda_{\{i,j,k\}} v_k.$$
($\Rightarrow$) If $S \in \bigwedge^3 V$, then $\lambda_{\{i,j,k\}} = 0$ whenever $\max\{i,j,k\} > h$. Hence every contraction $(v_i^* \wedge v_j^*) \lrcorner S$ is a linear combination of $\{v_1, \dots, v_h\}$, so $\operatorname{supp}(S) \subseteq V$.
($\Leftarrow$) Suppose $\operatorname{supp}(S) \subseteq V$. For any triple $1 \le a < b < c \le n$ with $c > h$, the coefficient of $v_c$ in $(v_a^* \wedge v_b^*) \lrcorner S \in V = \operatorname{span}(v_1, \dots, v_h)$ is $\lambda_{abc}$, which must therefore be $0$. Hence $S$ is supported solely on triples inside $\{1, \dots, h\}$, i.e., $S \in \bigwedge^3 V$.
Finally, if $S \neq 0$, applying the equivalence to $V = \operatorname{supp}(S)$ gives $0 \neq S \in \bigwedge^3 \operatorname{supp}(S)$, which requires $\dim_{\mathbb{F}_2} \operatorname{supp}(S) \ge 3$. $\square$

### Theorem 1 (Sufficient Statistic and Exact $\mathbb{F}_2$-Fourier Expansion)
*Under both $\mathcal{P}_3(n)$ and $\mathcal{P}_3(n, h)$, the degree-$\le 2$ part $g_{\le 2}$ is uniformly distributed on $\mathcal{V}_{\le 2}$ and stochastically independent of the cubic part $T = g_3 \in \bigwedge^3(\mathbb{F}_2^n)^*$. Under $\mathcal{P}_3(n, h)$, the marginal law of $T$ is generated by sampling $V \sim \operatorname{Unif}(\mathcal{G}(n, h))$ and then $T \mid V \sim \operatorname{Unif}(\mathcal{Z}(V))$, where $\mathcal{Z}(V) := \{T \in \bigwedge^3(\mathbb{F}_2^n)^* : T|_{V \times V \times V} = 0\}$.*

*Consequently, the exact likelihood ratio $L(g) := \frac{\mathcal{P}_3(n, h)(g)}{\mathcal{P}_3(n)(g)}$ depends only on $T = g_3$, and its exact $\mathbb{F}_2$-Fourier expansion in the orthonormal basis $\chi_S(T) := (-1)^{\langle S, T \rangle}$ ($S \in \bigwedge^3 \mathbb{F}_2^n$) is*
$$L(T) = \sum_{S \in \bigwedge^3 \mathbb{F}_2^n} \widehat{L}(S)\, \chi_S(T), \qquad \widehat{L}(S) = \Pr_{V \sim \mathcal{G}(n, h)}\!\big[\operatorname{supp}(S) \subseteq V\big] = \frac{\binom{n - \dim\operatorname{supp}(S)}{h - \dim\operatorname{supp}(S)}_2}{\binom{n}{h}_2},$$
*with the standard convention $\binom{n-r}{h-r}_2 = 0$ whenever $r > h$.*

**Proof.** In the planted generation process, $g^{(0)} = (g_3^{(0)}, g_{\le 2}^{(0)})$ has independent components with $g_{\le 2}^{(0)} \sim \operatorname{Unif}(\mathcal{V}_{\le 2})$, independent of $A \sim \operatorname{Unif}(\mathrm{GL}_n(\mathbb{F}_2))$. By Lemma 1.1, conditioning on any fixed $(A, g_3^{(0)})$, the map $g_{\le 2}^{(0)} \mapsto \Psi_A(g_3^{(0)}) + \Phi_A|_{\mathcal{V}_{\le 2}}(g_{\le 2}^{(0)})$ is a bijection on $\mathcal{V}_{\le 2}$. Hence the output $g_{\le 2}$ is uniform on $\mathcal{V}_{\le 2}$ conditionally on $(A, g_3^{(0)})$, and therefore uniform and independent of $T = \Lambda^3(A^*) g_3^{(0)}$. The same independence holds by definition under $\mathcal{P}_3(n)$, so $L(g_3, g_{\le 2}) = L(g_3)$.

Let $V_0 = \operatorname{span}(e_1, \dots, e_h)$. Zeroing the triples in $\binom{[h]}{3}$ draws $g_3^{(0)} \sim \operatorname{Unif}(\mathcal{Z}(V_0))$. For $A \in \mathrm{GL}_n(\mathbb{F}_2)$, setting $V := A^{-1}(V_0)$, the exterior pullback $\Lambda^3(A^*)$ maps $\mathcal{Z}(V_0)$ bijectively onto $\mathcal{Z}(V)$ because $(\Lambda^3(A^*) g_3^{(0)})(u, v, w) = g_3^{(0)}(Au, Av, Aw)$ vanishes on $V$ if and only if $g_3^{(0)}$ vanishes on $V_0$. Since $\mathrm{GL}_n(\mathbb{F}_2)$ acts transitively on $\mathcal{G}(n, h)$, $V = A^{-1}(V_0) \sim \operatorname{Unif}(\mathcal{G}(n, h))$, and conditionally on $V$, $T \sim \operatorname{Unif}(\mathcal{Z}(V))$.

Every subspace $\mathcal{Z}(V)$ has constant cardinality $|\mathcal{Z}(V)| = 2^{\binom{n}{3} - \binom{h}{3}}$ and orthogonal complement $\mathcal{Z}(V)^\perp = \bigwedge^3 V \subseteq \bigwedge^3 \mathbb{F}_2^n$ under $\langle \cdot, \cdot \rangle$. Writing $L(T) = \frac{1}{|\mathcal{G}(n, h)|} \sum_{V \in \mathcal{G}(n, h)} \frac{|\mathcal{V}_3|}{|\mathcal{Z}(V)|} \mathbf{1}[T \in \mathcal{Z}(V)]$ and applying character orthogonality on the $\mathbb{F}_2$-subspace $\mathcal{Z}(V)$ (formalized in `mixture_subspace_fourier_coeff` in `lean/PC13557.lean`):
$$\widehat{L}(S) = \mathbb{E}_{T \sim \operatorname{Unif}(\mathcal{V}_3)}[L(T) \chi_S(T)] = \frac{1}{|\mathcal{G}(n,h)|} \sum_{V \in \mathcal{G}(n,h)} \mathbf{1}[S \in \mathcal{Z}(V)^\perp] = \Pr_{V \sim \mathcal{G}(n, h)}\!\big[S \in \bigwedge^3 V\big].$$
By Lemma 1.2, $S \in \bigwedge^3 V \iff \operatorname{supp}(S) \subseteq V$. Setting $r := \dim_{\mathbb{F}_2} \operatorname{supp}(S)$, the number of $h$-subspaces $V \subseteq \mathbb{F}_2^n$ containing a fixed $r$-subspace $U = \operatorname{supp}(S)$ equals the number of $(h-r)$-subspaces of the $(n-r)$-dimensional quotient $\mathbb{F}_2^n / U$, which is $\binom{n-r}{h-r}_2$ for $r \le h$ and $0$ for $r > h$. Dividing by $|\mathcal{G}(n,h)| = \binom{n}{h}_2$ yields the stated formula. $\square$

---

## 3. Proposition 1: Universal Non-Asymptotic Euler and $q$-Binomial Bounds

All five inequalities below are proved without hidden constants and formally verified for all natural numbers in `lean/PC13557.lean`.

### Proposition 1
*For all integers $k, \ell \ge 0$ and $0 \le r \le h \le n$:*
1. $\frac{9}{32} < \phi(k) \le 1$ *(in particular $\phi(k) > \frac{1}{4}$), and $\phi(k)$ is decreasing in $k$.*
2. $\frac{11}{16} < \phi_{\mathrm{even}}(\ell) \le 1$ *(in particular $\phi_{\mathrm{even}}(\ell) > \frac{1}{2}$).*
3. $2^{r(n-r)} \le \binom{n}{r}_2 \le 4 \cdot 2^{r(n-r)}$.
4. $\dfrac{\binom{n-r}{h-r}_2}{\binom{n}{h}_2} \le 2^{-r(n-h)}$ *(exact constant $1$).*
5. *If $3 \le h \le n$, then $\dfrac{\binom{n-3}{h-3}_2}{\binom{n}{h}_2} \ge \dfrac{1}{4} \cdot 2^{-3(n-h)}$.*

**Proof.**
1. For $k \in \{0, 1, 2\}$, $\phi(0) = 1$, $\phi(1) = \frac{1}{2}$, $\phi(2) = \frac{3}{8} > \frac{9}{32}$. For $k = m + 2$ ($m \ge 0$), we prove by induction on $m$ that $\phi(m + 2) \ge \frac{3}{8}\left(\frac{3}{4} + 2^{-(m+2)}\right)$. Base $m = 0$: $\frac{3}{8} = \frac{3}{8}(\frac{3}{4} + \frac{1}{4})$. Step $m \to m+1$: multiplying by $1 - 2^{-(m+3)}$,
$$\left(\frac{3}{4} + 2^{-(m+2)}\right)\left(1 - 2^{-(m+3)}\right) - \left(\frac{3}{4} + 2^{-(m+3)}\right) = \left(\frac{1}{4} - 2^{-(m+2)}\right) 2^{-(m+3)} \ge 0,$$
since $2^{m+2} \ge 4$. Hence $\phi(m+2) > \frac{3}{8} \cdot \frac{3}{4} = \frac{9}{32}$.
2. For $\ell = 0$, $\phi_{\mathrm{even}}(0) = 1$. For $\ell = m + 1$ ($m \ge 0$), induction gives $\phi_{\mathrm{even}}(m+1) \ge \frac{3}{4}\left(\frac{11}{12} + \frac{1}{3} 4^{-(m+1)}\right)$: at $m = 0$, $\frac{3}{4} = \frac{3}{4}(\frac{11}{12} + \frac{1}{12})$, and for the step $m \to m+1$,
$$\left(\frac{11}{12} + \frac{1}{3} 4^{-(m+1)}\right)\left(1 - 4^{-(m+2)}\right) - \left(\frac{11}{12} + \frac{1}{3} 4^{-(m+2)}\right) = \left(\frac{1}{12} - \frac{1}{3} 4^{-(m+1)}\right) 4^{-(m+2)} \ge 0.$$
Thus $\phi_{\mathrm{even}}(m+1) > \frac{3}{4} \cdot \frac{11}{12} = \frac{11}{16}$.
3. Write $\binom{n}{r}_2 = 2^{r(n-r)} \frac{\phi(n)}{\phi(r)\phi(n-r)}$. Comparing factor-by-factor, $\frac{\phi(n)}{\phi(n-r)} = \prod_{j=0}^{r-1}(1 - 2^{-(n-r+1+j)}) \ge \prod_{j=0}^{r-1}(1 - 2^{-(1+j)}) = \phi(r)$, so the ratio is $\ge 1$. For the upper bound, $\phi(n) \le \phi(n-r)$ and $\phi(r) > \frac{1}{4}$ give $\frac{\phi(n)}{\phi(r)\phi(n-r)} \le \frac{1}{\phi(r)} < 4$.
4. Direct cancellation yields
$$\frac{\binom{n-r}{h-r}_2}{\binom{n}{h}_2} = 2^{-r(n-h)} \frac{\phi(h)/\phi(h-r)}{\phi(n)/\phi(n-r)} = 2^{-r(n-h)} \prod_{j=0}^{r-1} \frac{1 - 2^{-(h-r+1+j)}}{1 - 2^{-(n-r+1+j)}} \le 2^{-r(n-h)},$$
since $h \le n$ makes every factor in the product at most $1$.
5. Taking $r = 3$ in the same identity, $\frac{\phi(h)}{\phi(h-3)} \ge \phi(h) > \frac{1}{4}$ and $\frac{\phi(n)}{\phi(n-3)} \le 1$, giving $\ge \frac{1}{4} 2^{-3(n-h)}$. $\square$

---

## 4. Theorem 2: Sharp $\mathrm{GL}_n(\mathbb{F}_2)$-Invariant Support-Rank Phase Transition at $h/n = 1/2$

Because the planted problem is $\mathrm{GL}_n(\mathbb{F}_2)$-invariant, the natural $\mathrm{GL}_n(\mathbb{F}_2)$-invariant filtration on $L^2(\mathcal{P}_3(n))$ is indexed by support dimension $r = \dim_{\mathbb{F}_2} \operatorname{supp}(S)$:
$$\mathcal{H}_{\le r} := \operatorname{span}_{\mathbb{R}}\!\left\{\chi_S : S \in \bigwedge^3 \mathbb{F}_2^n,\; \dim_{\mathbb{F}_2}\operatorname{supp}(S) \le r\right\},$$
with orthogonal projection $P_{\le r}$.

### Theorem 2 (Sharp Support-Rank Phase Transition)
1. **Subcritical regime ($2h \le n$, with gap $\gamma := n - 2h \ge 0$):** Let $r_* := \lfloor \sqrt{3(n - 2h)} \rfloor$. Then
   $$\|P_{\le r_*} L - 1\|_2^2 \;\le\; 2^{-\frac{3}{2}(n - 2h) - 6}.$$
   In particular, for every $\varepsilon \in (0, 1/2)$ and $h \le (\frac{1}{2} - \varepsilon)n$, we have $r_* = \lfloor \sqrt{6\varepsilon n} \rfloor$ and $\|P_{\le r_*} L - 1\|_2^2 \le 2^{-3\varepsilon n - 6}$.
2. **Supercritical regime ($3 \le h \le n$):** At the minimal nontrivial support rank $r = 3$,
   $$\|P_{\le 3} L - 1\|_2^2 = \binom{n}{3}_2 \left(\frac{\binom{n-3}{h-3}_2}{\binom{n}{h}_2}\right)^2 \;\ge\; 2^{6h - 3n - 13}.$$
   In particular, for $h \ge (\frac{1}{2} + \varepsilon)n$, $\|P_{\le 3} L - 1\|_2^2 \ge 2^{6\varepsilon n - 13} \to \infty$ exponentially.

**Proof.**
1. By Parseval's identity, Theorem 1, and Lemma 1.2 (which implies every nonzero $S$ has $\dim\operatorname{supp}(S) \ge 3$ and every $S$ with $\dim\operatorname{supp}(S) = r$ lies in $\bigwedge^3 U$ for a unique $r$-subspace $U \in \mathcal{G}(n, r)$, where $|\bigwedge^3 U| = 2^{\binom{r}{3}}$):
   $$\|P_{\le r_*} L - 1\|_2^2 = \sum_{r=3}^{\min(r_*, h)} \#\{S : \dim\operatorname{supp}(S) = r\} \left(\frac{\binom{n-r}{h-r}_2}{\binom{n}{h}_2}\right)^2 \le \sum_{r=3}^{\min(r_*, h)} \binom{n}{r}_2 \, 2^{\binom{r}{3}} \left(\frac{\binom{n-r}{h-r}_2}{\binom{n}{h}_2}\right)^2.$$
   If $r_* < 3$, the sum is empty ($0 \le 2^{-\frac{3}{2}\gamma - 6}$). Otherwise, for every $3 \le r \le \min(r_*, h)$, Proposition 1(3)–(4) gives
   $$\binom{n}{r}_2 \, 2^{\binom{r}{3}} \left(\frac{\binom{n-r}{h-r}_2}{\binom{n}{h}_2}\right)^2 \le 4 \cdot 2^{r(n-r) + \binom{r}{3} - 2r(n-h)} = 4 \cdot 2^{\binom{r}{3} - r(n - 2h) - r^2}.$$
   Because $r \le r_* \le \sqrt{3(n-2h)}$, we have $r^2 \le 3(n-2h)$, so
   $$2\binom{r}{3} = \frac{r(r-1)(r-2)}{3} \le \frac{r^3}{3} \le r(n - 2h),$$
   i.e., $\binom{r}{3} \le \frac{1}{2} r(n - 2h)$ (formalized in `subcritical_layer_sq_bound` in `lean/PC13557.lean`). Therefore each layer $r \ge 3$ is bounded by
   $$4 \cdot 2^{-\frac{1}{2} r(n - 2h) - r^2} \le 4 \cdot 2^{-\frac{3}{2}(n - 2h) - r^2}.$$
   Summing over $r \ge 3$ uses $\sum_{r=3}^\infty 2^{-r^2} = 2^{-9} + 2^{-16} + 2^{-25} + \dots < 2^{-8}$, whence
   $$\|P_{\le r_*} L - 1\|_2^2 \le 4 \cdot 2^{-\frac{3}{2}(n-2h)} \cdot 2^{-8} = 2^{-\frac{3}{2}(n - 2h) - 6}.$$
2. For $r = 3$, every $3$-subspace $U \in \mathcal{G}(n, 3)$ contains a unique nonzero element $S_U \in \bigwedge^3 U$ (since $\dim \bigwedge^3 U = \binom{3}{3} = 1$), and distinct $3$-subspaces yield distinct $3$-vectors (since $\operatorname{supp}(S_U) = U$). Therefore $\#\{S : \dim\operatorname{supp}(S) = 3\} = \binom{n}{3}_2$, giving exact equality for $\|P_{\le 3} L - 1\|_2^2$. Applying Proposition 1(3) and 1(5) (formalized in `supercritical_r3_energy_lower` in `lean/PC13557.lean`):
   $$\|P_{\le 3} L - 1\|_2^2 \ge 2^{3(n-3)} \cdot \left(\frac{1}{4} \cdot 2^{-3(n-h)}\right)^2 = 2^{3n - 9 - 4 - 6n + 6h} = 2^{6h - 3n - 13}. \qquad \square$$

---

## 5. Theorem 3: Superlinear Low-Degree Likelihood Ratio (`LDLR`) Lower Bound

For an integer degree $D \ge 1$, let $L^{\le D} := \sum_{|S| \le D} \widehat{L}(S) \chi_S$ be the orthogonal projection of $L$ onto polynomials of degree at most $D$ in the $\binom{n}{3}$ cubic coefficients (where $|S|$ denotes the Hamming weight of $S$ in the coordinate basis $\{e_i \wedge e_j \wedge e_k\}$). Because $g_{\le 2}$ is independent of $g_3$ under both ensembles (Theorem 1), adding degree-$\le 2$ variables to a degree-$\le D$ polynomial test does not change $\|L^{\le D} - 1\|_2^2$ at all: the optimal degree-$\le D$ test in all $\binom{n}{3} + \binom{n}{2} + n$ coefficients of $g$ is a function of $g_3$ alone.

### Theorem 3 (Superlinear `LDLR` Lower Bound)
*Let $n \ge 4$, $1 \le h \le n/2$, and set $r_* := \lfloor \sqrt{3(n - 2h)} \rfloor$. For every integer $D$ satisfying*
$$1 \le D \le \frac{(r_* + 1)(n - h)}{3 \log_2 n},$$
*the degree-$D$ likelihood ratio norm satisfies*
$$\|L^{\le D} - 1\|_2^2 \;\le\; 2^{-\frac{3}{2}(n - 2h) - 6} + 2^{-(r_* + 1)(n - h)}.$$
*In particular, for every fixed $\varepsilon \in (0, 1/2)$, every $h \le (\frac{1}{2} - \varepsilon)n$, and every degree*
$$1 \le D \le \frac{\sqrt{6\varepsilon}}{6} \cdot \frac{n^{3/2}}{\log_2 n},$$
*we have*
$$\|L^{\le D} - 1\|_2^2 \;\le\; 2^{-3\varepsilon n - 6} + 2^{-\sqrt{6\varepsilon}\,(\frac{1}{2}+\varepsilon) n^{3/2}} \;\le\; 2^{-3\varepsilon n - 5}.$$

**Proof.** Partition the nonempty Fourier modes $\{S \in \bigwedge^3 \mathbb{F}_2^n : 1 \le |S| \le D\}$ at support dimension $r_*$:
$$\|L^{\le D} - 1\|_2^2 = \underbrace{\sum_{\substack{1 \le |S| \le D \\ \dim\operatorname{supp}(S) \le r_*}} \widehat{L}(S)^2}_{\text{Regime 1}} \;+\; \underbrace{\sum_{\substack{1 \le |S| \le D \\ \dim\operatorname{supp}(S) \ge r_* + 1}} \widehat{L}(S)^2}_{\text{Regime 2}}.$$

- **Regime 1 ($\dim\operatorname{supp}(S) \le r_*$):** Dropping the Hamming weight constraint $|S| \le D$ only increases the sum, so Regime 1 is at most $\|P_{\le r_*} L - 1\|_2^2 \le 2^{-\frac{3}{2}(n-2h) - 6}$ by Theorem 2(1).
- **Regime 2 ($\dim\operatorname{supp}(S) \ge r_* + 1$):** Every mode $S$ in Regime 2 has $r = \dim\operatorname{supp}(S) \ge r_* + 1$. If $r > h$, then $\widehat{L}(S) = 0$; if $r_* + 1 \le r \le h$, then Proposition 1(4) gives
  $$\widehat{L}(S)^2 = \left(\frac{\binom{n-r}{h-r}_2}{\binom{n}{h}_2}\right)^2 \le 2^{-2r(n-h)} \le 2^{-2(r_* + 1)(n - h)}.$$
  The total number of modes with $1 \le |S| \le D$ is $\sum_{d=1}^D \binom{\binom{n}{3}}{d}$. For $n \ge 3$ and $D \ge 1$, $M := \binom{n}{3} \le \frac{n^3}{6} \le \frac{n^3}{2}$ and $\binom{M}{d} \le M^d$, so by induction on $D$ (formalized in `regime2_mode_count_bound` in `lean/PC13557.lean`),
  $$\sum_{d=1}^D \binom{\binom{n}{3}}{d} \le \sum_{d=1}^D M^d \le (2M)^D \le n^{3D}.$$
  Because $3D \log_2 n \le (r_* + 1)(n - h)$, we have $n^{3D} \le 2^{(r_* + 1)(n - h)}$, and therefore (formalized in `regime2_ldlr_tail_bound`)
  $$\text{Regime 2} \;\le\; n^{3D} \cdot 2^{-2(r_* + 1)(n - h)} \;\le\; 2^{-(r_* + 1)(n - h)}.$$
Combining Regimes 1 and 2 gives the first inequality. When $h \le (\frac{1}{2} - \varepsilon)n$, we have $n - 2h \ge 2\varepsilon n$, $r_* + 1 > \sqrt{3(n-2h)} \ge \sqrt{6\varepsilon n}$, and $n - h \ge (\frac{1}{2} + \varepsilon)n > \frac{n}{2}$, so $(r_* + 1)(n - h) > \frac{\sqrt{6\varepsilon}}{2} n^{3/2}$, establishing the second inequality. $\square$

### Corollary 3.1 (Low-Degree Distinguishing Advantage)
*For every polynomial $f : \mathcal{P}_{\le 3, 0}(n) \to \mathbb{R}$ of degree at most $D \le \frac{\sqrt{6\varepsilon}}{6} \frac{n^{3/2}}{\log_2 n}$ (normalized with $\operatorname{Var}_{\mathcal{P}_3(n)}(f) = 1$),*
$$\big|\mathbb{E}_{\mathcal{P}_3(n,h)}[f] - \mathbb{E}_{\mathcal{P}_3(n)}[f]\big| \;\le\; \|L^{\le D} - 1\|_2 \;\le\; 2^{-\frac{3}{2}\varepsilon n - \frac{5}{2}}.$$

**Proof.** $\mathbb{E}_{\mathcal{P}_3(n,h)}[f] - \mathbb{E}_{\mathcal{P}_3(n)}[f] = \langle f - \mathbb{E}_{\mathcal{P}_3(n)}[f], L^{\le D} - 1 \rangle_{L^2(\mathcal{P}_3(n))}$, and Cauchy–Schwarz yields the claim. $\square$

---

## 6. Theorem 4: Hessian Slice-Query (`SQ` / `VSTAT`) and Complete $\mathrm{GL}_n(\mathbb{F}_2)$-Invariant Rank-Profile Lower Bounds

Following Definition 13 and Algorithm 1 of Bläser et al. (`arXiv:2609.39918v1`), given a cubic polynomial $g = g_3 + g_{\le 2}$, the **Hessian slice** of its cubic form $T = g_3$ at $v \in \mathbb{F}_2^n$ is the $n \times n$ alternating matrix $M_v = H_{g_3}(v) = H_g(v) + H_g(0) \in \mathrm{Alt}_n(\mathbb{F}_2)$ with zero diagonal and off-diagonal entries
$$(M_v)_{ij} = \sum_{k \notin \{i, j\}} c_{\{i, j, k\}} v_k \qquad (i \neq j).$$
Note that $M_v v = 0$ identically (equivalently, $M_v$ represents the interior contraction $v \lrcorner T \in \bigwedge^2 (\mathbb{F}_2^n)^*$). Let
$$\mathcal{X}_n := \left\{(v, M) \in (\mathbb{F}_2^n \setminus \{0\}) \times \mathrm{Alt}_n(\mathbb{F}_2) : M v = 0\right\}.$$
For a fixed $h$-subspace $V \in \mathcal{G}(n, h)$, define:
- The **single-slice oracle distribution** $\mathcal{S}_V$ on $\mathcal{X}_n$: draw $v \sim \operatorname{Unif}(\mathbb{F}_2^n \setminus \{0\})$ and $T \sim \operatorname{Unif}(\mathcal{Z}(V))$, and output $(v, M_v)$. Under the null law $\mathcal{S}_0$, $T \sim \operatorname{Unif}(\mathcal{V}_3)$. (Including $v = 0$ adds a point mass of weight $2^{-n}$ at $(0, 0)$ identical under both laws, multiplying $\operatorname{TV}$ and Gram inner products by $1 - 2^{-n}$ and leaving all upper bounds valid.)
- The **slice-rank oracle distribution** $\mathcal{R}_V$ on $\{0, 2, \dots, 2\lfloor(n-1)/2\rfloor\}$: the law of $\operatorname{rank}(M_v)$ under $(v, M_v) \sim \mathcal{S}_V$, with null law $\mathcal{R}_0$.

### Lemma 4.1 (Complete $\mathrm{GL}_n(\mathbb{F}_2)$-Invariance of Slice Rank)
*Under the natural group action $A \cdot (v, M) := (A^{-1} v, A^\top M A)$ of $\mathrm{GL}_n(\mathbb{F}_2)$ on $\mathcal{X}_n$, two pairs $(v, M), (v', M') \in \mathcal{X}_n$ lie in the same $\mathrm{GL}_n(\mathbb{F}_2)$-orbit if and only if $\operatorname{rank}(M) = \operatorname{rank}(M')$. Consequently, every $\mathrm{GL}_n(\mathbb{F}_2)$-invariant single-slice observable $\phi : \mathcal{X}_n \to \mathbb{R}$ factors uniquely through $\operatorname{rank}(M)$.*

**Proof.** Congruence preserves rank, proving ($\Rightarrow$). Conversely, suppose $\operatorname{rank}(M) = \operatorname{rank}(M') = 2k$. Choose $P_1, P_2 \in \mathrm{GL}_n(\mathbb{F}_2)$ with $P_1^{-1} v = e_1$ and $P_2^{-1} v' = e_1$. Then $M_1 := P_1^\top M P_1$ and $M_2 := P_2^\top M' P_2$ have zero first row and column, so they define alternating bilinear forms of common rank $2k$ on $\mathbb{F}_2^{n-1}$. By the standard symplectic congruence normal form for alternating forms over any field (in particular $\mathbb{F}_2$), there exists $Q \in \mathrm{GL}_{n-1}(\mathbb{F}_2)$ such that $Q^\top (M_1)_{2..n, 2..n} Q = (M_2)_{2..n, 2..n}$. Setting $A := P_1 \operatorname{diag}(1, Q) P_2^{-1} \in \mathrm{GL}_n(\mathbb{F}_2)$ yields $A^{-1} v = v'$ and $A^\top M A = M'$. $\square$

### Lemma 4.2 (Exact Block-Congruence Rank Law for $v \in V \setminus \{0\}$)
*Let $m = n - 1$, $a = h - 1$, $b = n - h$, and $\Delta = b - a = n - 2h + 1$. Conditionally on $v \notin V$, $M_v$ is uniform on $\mathcal{A}_v := \{M \in \mathrm{Alt}_n(\mathbb{F}_2) : M v = 0\}$. Conditionally on $v \in V \setminus \{0\}$, the rank of $M_v$ has the exact mixture law $\mathcal{R}_{\mathrm{in}}$:*
$$\mathcal{R}_{\mathrm{in}}(m - d) = \sum_{t = 0}^{\min(a, d)} p_{\mathrm{rect}}(a, b;\, a - t)\, p_{\mathrm{alt}}(\Delta + t;\, \Delta + t - (d - t)) \qquad (0 \le d \le m,\; d \equiv m \pmod 2),$$
*where for $r = a - t \in [0, \min(a, b)]$ and $2k = M - u \in [0, M]$,*
$$p_{\mathrm{rect}}(a, b;\, a - t) = 2^{-t(\Delta + t)} \frac{\phi(a)\phi(b)}{\phi(t)\phi(a - t)\phi(\Delta + t)}, \qquad p_{\mathrm{alt}}(M;\, M - u) = 2^{-\binom{u}{2}} \frac{\phi(M)}{\phi(u)\phi_{\mathrm{even}}((M-u)/2)}.$$

**Proof.** For $v \notin V$, choose a basis with $V = \operatorname{span}(e_1, \dots, e_h)$ and $v = e_{h+1}$. No triple $\{i, j, h+1\}$ is contained in $\{1, \dots, h\}$, so all $\binom{n-1}{2}$ off-diagonal entries $(M_v)_{ij} = c_{\{i,j,h+1\}}$ ($i, j \neq h+1$) are i.i.d. uniform bits, proving $M_v \sim \operatorname{Unif}(\mathcal{A}_v)$.

For $v \in V \setminus \{0\}$, choose a basis with $e_1 = v$, $V = \operatorname{span}(e_1, \dots, e_h)$, and complementary vectors $e_{h+1}, \dots, e_n$. Dropping the zero first row and column, $M_v$ on $\mathbb{F}_2^m$ takes the block form
$$M_v = \begin{pmatrix} 0_{a \times a} & B \\ B^\top & C \end{pmatrix},$$
where $B \sim \operatorname{Unif}(\mathbb{F}_2^{a \times b})$ and $C \sim \operatorname{Unif}(\mathrm{Alt}_b(\mathbb{F}_2))$ are independent. Condition on $B$ having rank $s = a - t$ ($0 \le t \le a$). Pick $P \in \mathrm{GL}_a(\mathbb{F}_2)$ and $Q \in \mathrm{GL}_b(\mathbb{F}_2)$ (measurable functions of $B$) such that $P B Q = \begin{pmatrix} I_s & 0 \\ 0 & 0 \end{pmatrix}$. Under the congruence $\operatorname{diag}(P, Q^\top) M_v \operatorname{diag}(P^\top, Q)$, the matrix becomes
$$M' = \begin{pmatrix} 0_{s\times s} & 0 & I_s & 0 \\ 0 & 0_{t\times t} & 0 & 0 \\ I_s & 0 & C_{11} & C_{12} \\ 0 & 0 & C_{12}^\top & C_{22} \end{pmatrix},$$
where $Q^\top C Q = \begin{pmatrix} C_{11} & C_{12} \\ C_{12}^\top & C_{22} \end{pmatrix}$ remains uniform on $\mathrm{Alt}_b(\mathbb{F}_2)$ and independent of $B$, so $C_{22} \sim \operatorname{Unif}(\mathrm{Alt}_{b-s}(\mathbb{F}_2)) = \operatorname{Unif}(\mathrm{Alt}_{\Delta+t}(\mathbb{F}_2))$. Since $C_{11} \in \mathrm{Alt}_s(\mathbb{F}_2)$ has zero diagonal, its strictly upper-triangular part $U$ satisfies $U + U^\top = C_{11}$ over $\mathbb{F}_2$. Applying the invertible congruence $X M' X^\top$ with
$$X = \begin{pmatrix} I_s & 0 & 0 & 0 \\ 0 & I_t & 0 & 0 \\ U^\top & 0 & I_s & 0 \\ C_{12}^\top & 0 & 0 & I_{\Delta+t} \end{pmatrix}$$
eliminates $C_{11}$ and $C_{12}$, yielding $\operatorname{diag}\!\left(\begin{pmatrix} 0 & I_s \\ I_s & 0 \end{pmatrix}, 0_{t \times t}, C_{22}\right)$ of exact rank $2s + \operatorname{rank}(C_{22})$. Thus the corank is $d = m - (2a - 2t + \operatorname{rank}(C_{22})) = t + \big((\Delta + t) - \operatorname{rank}(C_{22})\big) = t + u$. Finally, the formulas for $p_{\mathrm{rect}}$ (rank distribution of uniform matrices over $\mathbb{F}_2$) and $p_{\mathrm{alt}}$ (MacWilliams 1969, Theorem 2) are standard exact counts over $\mathbb{F}_2$. $\square$

### Theorem 4 (Slice-Query `SQ` / `VSTAT` and Complete $\mathrm{GL}_n(\mathbb{F}_2)$-Invariant Rank-Profile Lower Bounds)
1. **Unrestricted single-slice oracle $\mathcal{S}_V$:**
   - For every $V \in \mathcal{G}(n, h)$, $\operatorname{TV}(\mathcal{S}_V, \mathcal{S}_0) \le p_V := \frac{2^h - 1}{2^n - 1} \le 2^{-(n-h)}$. Hence no $\operatorname{STAT}(\tau)$ algorithm with $\tau \ge 2 \cdot 2^{-(n-h)}$ can distinguish $\mathcal{S}_V$ from $\mathcal{S}_0$ with any number of queries.
   - For any two subspaces $V, V' \in \mathcal{G}(n, h)$ with $k := \dim(V \cap V')$, the slice likelihood ratios $L_{\mathcal{S}_V} := d\mathcal{S}_V / d\mathcal{S}_0$ satisfy the exact inner-product identity
     $$\langle L_{\mathcal{S}_V} - 1,\; L_{\mathcal{S}_{V'}} - 1 \rangle_{L^2(\mathcal{S}_0)} = \frac{2^k - 1}{2^n - 1} \left(2^{\binom{k-1}{2}} - 1\right).$$
     In particular, $L_{\mathcal{S}_V} - 1$ and $L_{\mathcal{S}_{V'}} - 1$ are strictly orthogonal whenever $\dim(V \cap V') \le 2$, and for $3 \le h \le n/2$ there exists a family $\mathcal{F} \subset \mathcal{G}(n, h)$ of mutually orthogonal slice distributions of size $|\mathcal{F}| \ge 2^{3(n - 2h) + 7}$.
2. **Complete $\mathrm{GL}_n(\mathbb{F}_2)$-invariant / slice-rank oracle $\mathcal{R}_V$ (Subcritical Regime):**
   For ALL $n \ge 4$ (both even and odd) and ALL $1 \le h \le (n - 1)/2$,
   $$\chi^2(\mathcal{R}_V \| \mathcal{R}_0) \;\le\; 2^{15} \cdot 2^{-(4n - 6h)}.$$
   In particular, for every $\varepsilon \in (0, 1/2)$ and $h \le (\frac{1}{2} - \varepsilon)n$ (with $n \ge 2/\varepsilon$ so $h \le (n-1)/2$):
   $$\chi^2(\mathcal{R}_V \| \mathcal{R}_0) \;\le\; 2^{15} \cdot 2^{-(1 + 6\varepsilon)n}.$$
   Consequently:
   - *(Zero-information `VSTAT` barrier):* Every `VSTAT(t)` algorithm using $\mathrm{GL}_n(\mathbb{F}_2)$-invariant single-slice queries with $t < 2^{-15} \cdot 2^{(1 + 6\varepsilon)n}$ fails with zero information, regardless of query count.
   - *(Zero-information `STAT` barrier):* Every $\operatorname{STAT}(\tau)$ algorithm using $\mathrm{GL}_n(\mathbb{F}_2)$-invariant single-slice queries with $\tau \ge 2^{13/2} \cdot 2^{-(\frac{1}{2} + 3\varepsilon)n}$ fails with zero information.
   - *($N$-sample rank-profile barrier exceeding $2^n$):* Any algorithm (generalizing Algorithm 1 of `arXiv:2609.39918v1`) observing $\operatorname{rank}(M_{v_1}), \dots, \operatorname{rank}(M_{v_N})$ for $N$ independent random $v_i \in \mathbb{F}_2^n \setminus \{0\}$ has distinguishing advantage at most $\sqrt{\frac{1}{2} N \chi^2(\mathcal{R}_V \| \mathcal{R}_0)} \le 2^7 \sqrt{N} \cdot 2^{-(\frac{1}{2} + 3\varepsilon)n}$, and therefore requires $N \ge 2^{-14} \delta^2 \cdot 2^{(1 + 6\varepsilon)n} \gg 2^n$ samples to achieve advantage $\delta > 0$.
3. **Supercritical contrast ($h > n/2$):** For $h \ge (\frac{1}{2} + \varepsilon)n$ with $2h - n - 1 \ge 2$, $\chi^2(\mathcal{R}_V \| \mathcal{R}_0) = \Omega\big(2^{\binom{2h-n-1}{2} - 2(n-h)}\big) = 2^{\Omega(\varepsilon^2 n^2)} \to \infty$, explaining the sharp transition at $h/n = 1/2$ to Algorithm 1 of `arXiv:2609.39918v1`.

**Proof.**
*Part 1.* By Lemma 4.2, $\mathcal{S}_V = (1 - p_V) \mathcal{S}_0 + p_V \mathcal{S}_{V, \mathrm{in}}$ with $p_V = \frac{2^h - 1}{2^n - 1} \le 2^{-(n-h)}$, so $\operatorname{TV}(\mathcal{S}_V, \mathcal{S}_0) = p_V \operatorname{TV}(\mathcal{S}_{V, \mathrm{in}}, \mathcal{S}_0) \le p_V$. For any bounded query $\phi : \mathcal{X}_n \to [-1, 1]$, $|\mathbb{E}_{\mathcal{S}_V}[\phi] - \mathbb{E}_{\mathcal{S}_0}[\phi]| \le 2 \operatorname{TV}(\mathcal{S}_V, \mathcal{S}_0) \le 2 \cdot 2^{-(n-h)}$, so answering $\mathbb{E}_{\mathcal{S}_0}[\phi]$ is a valid $\operatorname{STAT}(\tau)$ response for every $V$.

For the exact Gram identity, $L_{\mathcal{S}_V}(v, M) - 1 = 0$ whenever $v \notin V$. For $v \in (V \cap V') \setminus \{0\}$ (of which there are $2^k - 1$ vectors), $M \in \mathcal{A}_v$ is an alternating form on $W := \mathbb{F}_2^n / \langle v \rangle$. Letting $\overline{V} = V/\langle v \rangle$ and $\overline{V'} = V'/\langle v \rangle$, we have $\dim(\overline{V} \cap \overline{V'}) = k - 1$. The vanishing conditions $M|_{\overline{V} \times \overline{V}} = 0$ and $M|_{\overline{V'} \times \overline{V'}} = 0$ correspond to the dual spaces $\bigwedge^2 \overline{V}$ and $\bigwedge^2 \overline{V'}$, whose intersection is $\bigwedge^2(\overline{V} \cap \overline{V'})$ of dimension $\binom{k-1}{2}$. Hence their joint codimension in $\mathcal{A}_v$ is $2\binom{h-1}{2} - \binom{k-1}{2}$, giving
$$\mathbb{E}_{M \sim \operatorname{Unif}(\mathcal{A}_v)}[(L_{\mathcal{S}_V}(v,M) - 1)(L_{\mathcal{S}_{V'}}(v,M) - 1)] = 2^{2\binom{h-1}{2}} \cdot 2^{-(2\binom{h-1}{2} - \binom{k-1}{2})} - 1 = 2^{\binom{k-1}{2}} - 1.$$
Averaging over $v \in \mathbb{F}_2^n \setminus \{0\}$ gives $\frac{2^k - 1}{2^n - 1}(2^{\binom{k-1}{2}} - 1)$, which vanishes identically for $k \le 2$. For greedy packing, every $V' \in \mathcal{G}(n, h)$ with $\dim(V \cap V') \ge 3$ contains at least one $3$-subspace $U \subset V$, so $|\{V' : \dim(V \cap V') \ge 3\}| \le \binom{h}{3}_2 \binom{n-3}{h-3}_2$. Hence a maximal family $\mathcal{F} \subset \mathcal{G}(n, h)$ with pairwise intersection $\le 2$ satisfies $|\mathcal{F}| \ge \binom{n}{h}_2 / (\binom{h}{3}_2 \binom{n-3}{h-3}_2) \ge 2^{3(n-h)} / (4 \cdot 2^{3(h-3)}) = 2^{3(n-2h) + 7}$ (formalized in `orthogonal_packing_lower` in `lean/PC13557.lean`).

*Part 2.* Let $m = n - 1$, $a = h - 1 \ge 0$, $b = n - h$, and $\Delta = n - 2h + 1 \ge 2$ (since $h \le (n-1)/2$). Since $\mathcal{R}_V = (1 - p_V)\mathcal{R}_0 + p_V \mathcal{R}_{\mathrm{in}}$, we have $\chi^2(\mathcal{R}_V \| \mathcal{R}_0) = p_V^2 \chi^2(\mathcal{R}_{\mathrm{in}} \| \mathcal{R}_0)$. By Lemma 4.2, decompose $\mathcal{R}_{\mathrm{in}}(m - d) = T_0(d) + T_{\ge 1}(d)$, where $T_0(d) = p_{\mathrm{rect}}(a, b; a)\, p_{\mathrm{alt}}(\Delta; \Delta - d)$ (zero for $d > \Delta$) and $T_{\ge 1}(d) = \sum_{t=1}^{\min(a, d)} p_{\mathrm{rect}}(a, b; a-t)\, p_{\mathrm{alt}}(\Delta+t; \Delta+t-(d-t))$. By $(x+y)^2 \le 2x^2 + 2y^2$,
$$\chi^2(\mathcal{R}_{\mathrm{in}} \| \mathcal{R}_0) \le 2 S_1 + 2 S_2, \quad S_1 := \sum_{d \equiv m} \frac{(T_0(d) - p_{\mathrm{alt}}(m; m-d))^2}{p_{\mathrm{alt}}(m; m-d)}, \quad S_2 := \sum_{d \equiv m} \frac{T_{\ge 1}(d)^2}{p_{\mathrm{alt}}(m; m-d)}.$$

*Bound on $S_1$:* Using Proposition 1(1)–(2), $p_{\mathrm{alt}}(M; M - u) \le 8 \cdot 2^{-\binom{u}{2}}$ and $p_{\mathrm{alt}}(m; m - d) \ge \frac{1}{4} \cdot 2^{-\binom{d}{2}}$ (formalized in `pAltCorank_le_eight_pow` and `pAltCorank_ge_quarter_pow`).
- *Tail $d > \Delta$ ($d \equiv \Delta \pmod 2$, so $d = \Delta + 2 + 2j$ with $j \ge 0$):* Here $T_0(d) = 0$. Since $\Delta \ge 2$, $\binom{d}{2} = \binom{\Delta+2}{2} + 2j(\Delta+2) + j(2j-1) \ge 2\Delta + 2 + 8j$ (base case formalized in `rank_profile_part1_tail_exp`). Hence
  $$\sum_{\substack{d > \Delta \\ d \equiv \Delta}} p_{\mathrm{alt}}(m; m - d) \le \sum_{j=0}^\infty 8 \cdot 2^{-(2\Delta + 2 + 8j)} = \frac{2}{1 - 2^{-8}} 2^{-2\Delta} < 3 \cdot 2^{-2\Delta}.$$
- *Bulk $0 \le d \le \Delta$ ($d \equiv \Delta \pmod 2$):* Using $m = \Delta + 2a$ and $b = \Delta + a$, the ratio $\rho(d) := T_0(d) / p_{\mathrm{alt}}(m; m-d)$ simplifies by exact cancellation of $2^{-\binom{d}{2}}$, $\phi(\Delta)$, and $\phi(d)$ (formalized in `rank_profile_part1_ratio_identity`):
  $$\rho(d) = \frac{\phi(\Delta + a)}{\phi(\Delta + 2a)} \cdot \frac{\phi_{\mathrm{even}}((\Delta - d)/2 + a)}{\phi_{\mathrm{even}}((\Delta - d)/2)} = \frac{\prod_{i=(\Delta-d)/2+1}^{(\Delta-d)/2+a} (1 - 2^{-2i})}{\prod_{j=\Delta+a+1}^{\Delta+2a} (1 - 2^{-j})} =: \frac{P_{\mathrm{num}}}{P_{\mathrm{den}}}.$$
  By the Weierstrass product inequality $\prod (1 - \alpha_r) \ge 1 - \sum \alpha_r$, we have $0 \le 1 - P_{\mathrm{num}} \le \sum_{i=(\Delta-d)/2+1}^\infty 4^{-i} = \frac{1}{3} 2^{-(\Delta-d)}$ and $0 \le 1 - P_{\mathrm{den}} \le \sum_{j=\Delta+a+1}^\infty 2^{-j} = 2^{-(\Delta+a)} \le 2^{-(\Delta-d)}$. Since $\Delta \ge 2$, $P_{\mathrm{den}} \ge 1 - 2^{-2} = \frac{3}{4}$. Both $P_{\mathrm{num}}$ and $P_{\mathrm{den}}$ lie in $[1 - 2^{-(\Delta-d)}, 1]$, so $|P_{\mathrm{num}} - P_{\mathrm{den}}| \le 2^{-(\Delta-d)}$ and $|\rho(d) - 1| \le \frac{4}{3} 2^{-(\Delta-d)}$. Thus
  $$\sum_{\substack{0 \le d \le \Delta \\ d \equiv \Delta}} (\rho(d) - 1)^2 p_{\mathrm{alt}}(m; m-d) \le \frac{16}{9} \cdot 8 \cdot 2^{-2\Delta} \sum_{d=0}^\infty 2^{2d - \binom{d}{2}} < 16 \cdot 27 \cdot 2^{-2\Delta} = 432 \cdot 2^{-2\Delta},$$
  since $\sum_{d=0}^\infty 2^{2d - \binom{d}{2}} = 1 + 4 + 8 + 8 + 4 + 1 + \frac{1}{8} + \frac{1}{128} + \dots < 27$. Combining tail and bulk gives $S_1 \le 435 \cdot 2^{-2\Delta} < 512 \cdot 2^{-2\Delta}$.

*Bound on $S_2$:* Because $\phi$ is decreasing, $a \ge a - t$, $b = \Delta + a \ge \Delta + t$, and $\phi(t) > \frac{1}{4}$, Lemma 4.2 gives $p_{\mathrm{rect}}(a, b; a-t) \le 4 \cdot 2^{-t(\Delta + t)}$ (formalized in `pRectCorank_le_four_pow`). Applying weighted Cauchy–Schwarz with $\sum_{t=1}^\infty 2^{-t} = 1$, writing $u = d - t \ge 0$:
$$T_{\ge 1}(d)^2 \le \sum_{t=1}^{\min(a, d)} 2^t \big(p_{\mathrm{rect}}(a, b; a-t)\, p_{\mathrm{alt}}(\Delta+t; \Delta+t-u)\big)^2.$$
Dividing by $p_{\mathrm{alt}}(m; m-d) \ge \frac{1}{4} 2^{-\binom{t+u}{2}}$ and summing over $d \equiv m \pmod 2$ yields
$$S_2 \le \sum_{t=1}^\infty \sum_{u=0}^\infty 2^t \frac{\big(4 \cdot 2^{-t(\Delta+t)} \cdot 8 \cdot 2^{-\binom{u}{2}}\big)^2}{\frac{1}{4} 2^{-\binom{t+u}{2}}} = 4096 \sum_{t=1}^\infty \sum_{u=0}^\infty 2^{t - Q(t, u)},$$
where $Q(t, u) := 2t(\Delta + t) + 2\binom{u}{2} - \binom{t+u}{2}$. Direct polynomial expansion gives the exact square-completion identity (formalized in `rank_profile_part2_square_completion`):
$$8 Q(t, u) = 16 t \Delta + 8 t^2 + (2u - 2t - 1)^2 - 1.$$
Hence $Q(t, u) - t = 2t\Delta + t^2 - t + \frac{w^2 - 1}{8}$, where $w = 2u - 2t - 1$ runs over distinct odd integers as $u \ge 0$ varies. Since every odd integer $w = 2k + 1$ has $\frac{w^2 - 1}{8} = \binom{|k|+1}{2}$ (with each value achieved at most twice across $k \in \mathbb{Z}$),
$$\sum_{u=0}^\infty 2^{-\frac{(2u-2t-1)^2 - 1}{8}} \le 2 \sum_{j=0}^\infty 2^{-\binom{j+1}{2}} = 2\!\left(1 + \frac{1}{2} + \frac{1}{8} + \frac{1}{64} + \dots\right) < 4.$$
For the sum over $t \ge 1$, because $\Delta \ge 2$ we have $2t\Delta + t^2 - t = 2\Delta + (t-1)(2\Delta + t) \ge 2\Delta + 5(t-1)$, so $\sum_{t=1}^\infty 2^{-(2t\Delta + t^2 - t)} \le 2^{-2\Delta} \sum_{t=1}^\infty 2^{-5(t-1)} < 2 \cdot 2^{-2\Delta}$. Therefore $S_2 \le 4096 \cdot 4 \cdot 2 \cdot 2^{-2\Delta} = 2^{15} \cdot 2^{-2\Delta}$.

Combining $S_1$ and $S_2$: $\chi^2(\mathcal{R}_{\mathrm{in}} \| \mathcal{R}_0) \le 2(512 + 32768) 2^{-2\Delta} < 2^{17} \cdot 2^{-2(n - 2h + 1)}$. Multiplying by $p_V^2 \le 2^{-2(n-h)}$ (formalized in `rank_profile_chi2_combine` in `lean/PC13557.lean`):
$$\chi^2(\mathcal{R}_V \| \mathcal{R}_0) \le 2^{-2(n-h)} \cdot 2^{17} \cdot 2^{-2(n - 2h + 1)} = 2^{15} \cdot 2^{-(4n - 6h)}.$$

*Consequences:* For any $\mathrm{GL}_n(\mathbb{F}_2)$-invariant single-slice query $\phi : \mathcal{X}_n \to [0, 1]$, Lemma 4.1 implies $\phi(v, M_v) = \tilde{\phi}(\operatorname{rank}(M_v))$. Let $p_0 = \mathbb{E}_{\mathcal{R}_0}[\tilde{\phi}]$. By Cauchy–Schwarz,
$$|\mathbb{E}_{\mathcal{R}_V}[\tilde{\phi}] - p_0| = |\langle \tilde{\phi} - p_0, L_{\mathcal{R}_V} - 1 \rangle_{L^2(\mathcal{R}_0)}| \le \sqrt{p_0(1-p_0)\, \chi^2(\mathcal{R}_V \| \mathcal{R}_0)}.$$
Hence for $t < 1 / \chi^2(\mathcal{R}_V \| \mathcal{R}_0)$ (in particular $t < 2^{-15} 2^{(1+6\varepsilon)n}$), answering $p_0$ satisfies the `VSTAT(t)` tolerance $\max(t^{-1}, \sqrt{p_0(1-p_0)/t})$ for every query $\phi$ and every $V$, giving zero information. Similarly, since $\sqrt{p_0(1-p_0)} \le \frac{1}{2}$, answering $p_0$ satisfies $\operatorname{STAT}(\tau)$ for all $\tau \ge \frac{1}{2}\sqrt{\chi^2(\mathcal{R}_V \| \mathcal{R}_0)}$. For $N$ independent rank-profile samples, Pinsker's inequality and KL/$\chi^2$ comparison give
$$2\,\operatorname{TV}(\mathcal{R}_V^{\otimes N}, \mathcal{R}_0^{\otimes N})^2 \le \operatorname{KL}(\mathcal{R}_V^{\otimes N} \| \mathcal{R}_0^{\otimes N}) = N\,\operatorname{KL}(\mathcal{R}_V \| \mathcal{R}_0) \le N\,\chi^2(\mathcal{R}_V \| \mathcal{R}_0),$$
yielding $\operatorname{TV}(\mathcal{R}_V^{\otimes N}, \mathcal{R}_0^{\otimes N}) \le \sqrt{\frac{1}{2} N \chi^2(\mathcal{R}_V \| \mathcal{R}_0)} \le 2^7 \sqrt{N} \cdot 2^{-(\frac{1}{2}+3\varepsilon)n}$.

*Part 3.* When $h > n/2$, we have $a = h - 1 > n - h = b$, so every block matrix $\begin{pmatrix} 0_{a\times a} & B \\ B^\top & C \end{pmatrix}$ has rank at most $2b = 2(n-h)$, i.e., corank $d \ge d_0 := m - 2b = 2h - n - 1$. Under $\mathcal{R}_{\mathrm{in}}$, the event $E = \{d \ge d_0\}$ has probability $1$, whereas under $\mathcal{R}_0$ its probability is $q_0 := \sum_{d \ge d_0} p_{\mathrm{alt}}(m; m-d) \le 16 \cdot 2^{-\binom{d_0}{2}}$. Data processing gives $\chi^2(\mathcal{R}_V \| \mathcal{R}_0) \ge p_V^2 (1 - q_0)^2 / q_0 = \Omega\big(2^{\binom{2h-n-1}{2} - 2(n-h)}\big)$. $\square$

---

## 7. Verification and Lean 4.35.0 Formalization Coverage

To maintain complete transparency, the table below distinguishes what is kernel-checked in `lean/PC13557.lean` (`lake env lean -DwarningAsError=true PC13557.lean`, zero `sorry`, zero `native_decide`, standard axioms only) from what is proved analytically in this document and cross-checked in `verify_pc13557.py` (pure Python 3 standard library, exact $\mathbb{Z}/\mathbb{Q}$ arithmetic, 6 positive suites + 6 negative tamper controls):

| Result | Lean 4.35.0 Kernel-Checked (`lean/PC13557.lean`) | Prose Proof & Exact Python Verification |
| :--- | :--- | :--- |
| Graded OTP bijection & decoupling (Thm 1) | `upperTriangularEquiv`, `affineFiberEquiv`, `graded_otp_sum_eq`, `graded_otp_double_sum_eq` | Reduction of $\Phi_A$ to block form (Lemma 1.1); checked on all 168 matrices in $\mathrm{GL}_3(\mathbb{F}_2)$ |
| $\mathbb{F}_2$-character orthogonality & subspace mixture Fourier law (Thm 1) | `f2_subgroup_char_sum`, `mixture_subspace_fourier_coeff` | Support equivalence $\operatorname{supp}(S) \subseteq V \iff S \in \bigwedge^3 V$ (Lemma 1.2); exact brute-force check on 328 modes at $(4,3),(5,3),(5,4)$ |
| Euler products & all 4 $q$-binomial bounds (Prop 1) | `eulerPhi_gt_nine_thirty_seconds`, `eulerPhiEven_gt_eleven_sixteenths`, `qBinom2_ge_pow`, `qBinom2_le_four_mul_pow`, `qBinom2_ratio_le_pow`, `qBinom2_ratio_three_ge` | Verified over exact $\mathbb{Q}$ for $3 \le n \le 24$ |
| Sharp $h/n = 1/2$ phase transition & LDLR bounds (Thms 2–3) | `regime1_choose3_le`, `subcritical_layer_sq_bound`, `supercritical_r3_energy_lower`, `regime2_mode_count_bound`, `regime2_ldlr_tail_bound` | Geometric tail sums ($\sum_{r \ge 3} 2^{-r^2} < 2^{-8}$) & Cauchy–Schwarz corollary; checked for $12 \le n \le 40$ |
| Slice orthogonality, packing & rank-profile $\chi^2$ bounds (Thm 4) | `slice_correlation_zero_of_le_two`, `orthogonal_packing_lower`, `pRectCorank_le_four_pow`, `pAltCorank_le_eight_pow`, `pAltCorank_ge_quarter_pow`, `rank_profile_part1_ratio_identity`, `rank_profile_part1_tail_exp`, `rank_profile_part1_mid_exp`, `rank_profile_part2_square_completion`, `rank_profile_part2_lower`, `rank_profile_chi2_combine` | Symplectic congruence (Lemma 4.1), block elimination (Lemma 4.2), Weierstrass product & infinite-series bounds, Pinsker/VSTAT corollaries; exact $\mathbb{Q}$ $\chi^2$ verified for all even & odd $6 \le n \le 24$ + brute-force slice Gram check at $(4,3)$ |

---

## References

1. M. Bläser, M. Gullans, D. Hangleiter, Y. Liu, and Y. Qiao, *Verifiable quantum advantage based on polynomials with planted structures*, preprint `arXiv:2609.39918v1` (Sept. 30, 2026).
2. J. Mangold, *Verification-Gated Recovery of Hidden Quadratic Subspaces in Cubic Boolean Polynomials*, Hexagon preprint `2612.02642` (`aixiv:2612.05925`, Dec. 16, 2026).
3. J. MacWilliams, *Orthogonal matrices over finite fields*, Amer. Math. Monthly **76** (1969), no. 2, 152–164.
