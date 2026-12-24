# PC-13557: Exact Fourier Spectrum, Low-Degree Hardness, and $\mathrm{GL}_n(\mathbb{F}_2)$-Invariant Slice-Query Lower Bounds for Planted Cubic IQP Circuits

## Scope

This package presents a **partial result** on `PC-13557` (*Average-case hardness of detecting a planted independent space in cubic IQP circuits*, Conjecture 2 of Bläser, Gullans, Hangleiter, Liu, and Qiao, `arXiv:2609.39918v1`). It completely resolves and exceeds the official entry point (*"Prove the lower bound for restricted algorithm classes such as low-degree tests or statistical queries"*):

- **Theorem 1:** Graded linear one-time-pad decoupling of $g_{\le 2}$ and exact $\mathbb{F}_2$-Fourier spectrum $\widehat{L}(S) = \binom{n - \dim\operatorname{supp}(S)}{h - \dim\operatorname{supp}(S)}_2 / \binom{n}{h}_2$.
- **Theorem 2:** Sharp $\mathrm{GL}_n(\mathbb{F}_2)$-invariant support-rank phase transition at $h/n = 1/2$.
- **Theorem 3:** Superlinear low-degree likelihood ratio (`LDLR`) lower bound up to degree $D = \Theta(\sqrt{\varepsilon}\,n^{3/2}/\log_2 n)$ in the subcritical regime $h \le (\frac{1}{2} - \varepsilon)n$.
- **Theorem 4:** Exact single-slice `STAT` / Gram-matrix orthogonality bounds and a complete $\mathrm{GL}_n(\mathbb{F}_2)$-invariant Hessian slice-rank $\chi^2$ bound $\chi^2(\mathcal{R}_V \| \mathcal{R}_0) \le 2^{15} \cdot 2^{-(4n - 6h)} \le 2^{15} \cdot 2^{-(1 + 6\varepsilon)n}$, giving $\Omega(2^{(1 + 6\varepsilon)n}) \gg 2^n$ `VSTAT` and $N$-sample lower bounds for all even and odd $n \ge 4$.

An unconditional $o(2^n)$ average-case lower bound against all randomized classical algorithms implies $\mathsf{P} \neq \mathsf{NP}$ and remains open.

## Files

- `PROOF.md` — Complete self-contained mathematical proof and honest Lean/verification coverage table.
- `paper/main.tex`, `paper/main.pdf` — Publication-formatted LaTeX paper and compiled PDF.
- `verify_pc13557.py` — Pure Python 3 standard-library exact $\mathbb{Z}/\mathbb{Q}$ verifier (6 positive suites + 6 negative tamper controls).
- `lean/PC13557.lean` — Lean 4.35.0 formalization of the graded one-time pad, $\mathbb{F}_2$-subspace Fourier transform, Euler product and $q$-binomial bounds, support-rank and `LDLR` bounds, and MacWilliams rank-profile identities and bounds (`0 sorry`, `0 native_decide`, standard axioms only).
- `check_lean.sh` — Verification runner invoking `lake env lean -DwarningAsError=true PC13557.lean`.

## Verification Commands

```sh
python3 -I -B -W error verify_pc13557.py
./check_lean.sh
```
