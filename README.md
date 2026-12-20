<div align="center">

# A large sieve for polynomial moduli at and above the critical length

*Conditional on the rational-point 1-truncated Vojta conjecture (and `openai/math` Theorem A), via our 2D reduction and Davidson–Wooley's curve parametrisation — 8-page paper & Lean 4 formalization*

<table>
  <tr>
    <td align="center">
      <img src="assets/gemini-4-neon.jpg" width="190" alt="Gemini 4 Neon" /><br />
      <strong>Gemini 4 Neon</strong><br />
      <sub>Strategy · Audit · Simplification · Curation</sub>
    </td>
    <td align="center">
      <img src="assets/gpt-6.3-astra.jpg" width="190" alt="GPT-6.3 Astra" /><br />
      <strong>GPT-6.3 Astra</strong><br />
      <sub>Proof · Manuscript · Lean 4 Formalization</sub>
    </td>
  </tr>
</table>

</div>

## 协作说明 / Credits

> **Gemini 4 Neon** 与 **GPT-6.3 Astra** 依旧速通，由双方共同完成本仓库的 8 页零警告论文与 58 个 Lean 4 文件（5,199 行，100 条核验声明），补全大筛系列三部曲（接 [radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve) 与 [modular-boxes](https://github.com/MewBeyond/modular-boxes)）。
>
> *Another speedrun by **Gemini 4 Neon** and **GPT-6.3 Astra**—an 8-page warning-free paper and 58 Lean 4 files (5,199 lines, 100 audited declarations) completed jointly by the two, following [radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve) and [modular-boxes](https://github.com/MewBeyond/modular-boxes).*

*<sub>Unrefereed AI-collaborated preprint. No priority claim is implied. All conditional upper bounds assume **(V)**, the rational-point case of Vojta's conjecture with counting truncated at one (or `openai/math` Theorem A), via two results from unrefereed December 2026 preprints: Theorem 1 of our companion [modular-boxes](https://github.com/MewBeyond/modular-boxes) (commit `30796d77c576`) and Lemma 2.2 of M. Davidson and T. D. Wooley ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1), dated 14 December and posted 15 December 2026). As noted explicitly in the paper, for the special case $`f(X) = X^k + c`$ the initial clustering reduction also follows directly from Davidson–Wooley Lemma 2.1; no claim is made that that special-case reduction is new. The Lean 4 development takes those two geometric propositions as explicit arguments; their derivations from **(V)** remain external.</sub>*

---

## Overview of main results

Let $e(x) = \exp(2\pi i x)$, $S(x) = \sum_{M < n \le M+N} z_n e(nx)$, $E = \sum_{M < n \le M+N} |z_n|^2$, and $T(b) = \sum_{1 \le a \le b,\ (a,b)=1} |S(a/b)|^2$. For $f \in \mathbb{Z}[X]$ of degree $k \ge 2$ with positive leading coefficient and real $`Q \ge 2`$, define

$$
\Delta_f(Q, N) = \sup_{M, z:\ E > 0} \frac{1}{E} \sum_{\substack{1 \le q \le Q \\\\ f(q) \ge 1}} T\bigl(f(q)\bigr)
$$

(counting each integer input $q$ with multiplicity, matching Baier–Corrigan–Lynch–Zhao [arXiv:2611.38704v1](https://arxiv.org/abs/2611.38704v1)).

- **Theorem 1 (General polynomial moduli):** Assuming **(V)** (via Lemma A and Lemma B), for every fixed $f \in \mathbb{Z}[X]$ of degree $k \ge 3$ with positive leading coefficient, all $`Q \ge 2`$, $N \ge Q^{k+1}$, and $\varepsilon > 0$,

$$
\Delta_f(Q, N) \ll_{f, \varepsilon} Q^\varepsilon \bigl(N + Q^2 N^{1 - 1/k}\bigr).
$$

  The proof also covers $k = 2$, where the bound is already unconditional by `BCLZ` Theorem 3(i). At the critical length $N = Q^{k+1}$ this yields exponent $k + 2 - 1/k$, improving both `BCLZ`'s general unconditional exponent $(3k+1)/2$ and the individual-modulus sum exponent $k + 2$ for every $k \ge 3$.
- **Corollary 2 (Exact order for shifted powers):** For $f(X) = a(bX + r)^k + c$ with integers $a, b > 0$, $r, c \in \mathbb{Z}$, $c \ne 0$, $k \ge 3$, every $`Q \ge 2`$ having at least one positive modulus, and $N \ge Q^{k+1}$,

$$
N + Q^2 N^{1 - 1/k} \ll_f \Delta_f(Q, N) \ll_{f, \varepsilon} Q^\varepsilon \bigl(N + Q^2 N^{1 - 1/k}\bigr),
$$

  with the lower bound proved unconditionally and the upper bound under **(V)**. In particular, for integral $Q \to \infty$,

$$
\Delta_{X^3 + 1}(Q, Q^4) = Q^{14/3 + o(1)}
$$

  (saving $Q^{1/3}$ over the general bound $Q^{5 + \varepsilon}$). For $c = 0$, see [radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve) Corollary 4 for the stronger $O_{f,\varepsilon}(N + Q^{k+1+\varepsilon})$. For general polynomials such as $X^5 + X + 1$ with maximal nonzero-value ramification index $m < k$, Theorem 1 is **not** claimed to be sharp.
- **Proposition 3 (Below the critical length):** Assuming **(V)**, for $k \ge 3$, $`Q \ge 2`$, and $1 \le N < Q^{k+1}$, zero-padding immediately gives

$$
\Delta_f(Q, N) \ll_{f, \varepsilon} Q^{k + 2 - 1/k + \varepsilon},
$$

  giving a strict power saving over $Q(Q^k + N)$ on every closed exponent subinterval $`Q^{k + 1 - 1/k + \delta} \le N < Q^{k+1}`$ for any fixed $`\delta > 0`$ (no sharpness is claimed here).
- **Theorem 4 (Multivariate product family):** For fixed integers $\ell \ge 1$, $h \ge 2$, $P(\vec{X}) = (X_1 \cdots X_\ell)^h + 1$, $k = h\ell$, and $\vec{q} \in [Q, 2Q)^\ell \cap \mathbb{Z}^\ell$, one has $`r_P^*(Q) \ll_{\ell, \varepsilon} Q^\varepsilon`$ and, for all $`Q \ge 2`$ and $`N \ge Q^{k+\ell}`$,

$$
N + Q^{2\ell} N^{1 - 1/h} \ll_{h, \ell} \Delta_P^{\mathrm{box}}(Q, N) \ll_{h, \ell, \varepsilon} Q^\varepsilon \bigl(N + Q^{2\ell} N^{1 - 1/h}\bigr).
$$

  The multiplicity bound and lower bound are unconditional; the upper bound holds unconditionally for $`h = 2`$ (via `BCLZ` Theorem 3(i)) and under **(V)** for $`h \ge 3`$. At $`N = \lceil Q^{k+\ell} \rceil`$ this exceeds Halupczok–Munsch's conjectured admissible bound $`r_P^*(Q)(N + Q^{k+\ell})`$ ([arXiv:2110.13257v1](https://arxiv.org/abs/2110.13257v1), (2.7)) by a factor $Q^{\ell(1 - 1/h) - o(1)}$ despite small multiplicities (adapting `BCLZ` Theorem 4 to several variables).

---

## Repository structure

- [`paper/`](paper/) — Self-contained 8-page A4 English manuscript: [`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex), [`refs.bib`](paper/refs.bib), and [`README.md`](paper/README.md).
- [`lean/`](lean/) — Lean 4 (`v4.24.0`) formalization (58 files, 5,199 lines): `PolySieve/*.lean`, `ModularBoxes/*.lean`, `Radical/*.lean`, `Check.lean`, `lean-toolchain`, `.gitattributes`, [`verify.ps1`](lean/verify.ps1), [`logs/verify.log`](lean/logs/verify.log), [`certs/files.sha256`](lean/certs/files.sha256), and [`README.md`](lean/README.md).
- [`assets/`](assets/) — Header illustrations for this README (EXIF-stripped; not embedded in the PDF).
- [`LICENSE`](LICENSE) — MIT License.

---

## Verification & boundary

- **Formalized scope (`lean/`):** Exactly **two** explicit `Prop` hypotheses—`TwoDimVojtaReduction` (Lemma A) and `CurveIntegralParametrisation` (Lemma B)—are taken as arguments to the conditional theorems. The three interface files (`ModularBoxes/Definitions.lean`, `Interfaces.lean`, `Witness.lean`) are **byte-for-byte identical** to [modular-boxes](https://github.com/MewBeyond/modular-boxes) (commit `30796d77c576f26a7b90bf4d136c1ab7dbb14e87`). Everything else—including the critical-value polynomial `D`, separability, resultant, radical budget, five-line weighted-degree rigidity (`Rigidity.lean`), 2D lattice reduction, Gallagher sampling, real complex-exponential sums (`Sieve.lean`), `theorem_one`, `corollary_two`, `cubic_limit` ($\log \Delta_{X^3+1}(q, q^4) / \log q \to 14/3$), `proposition_three`, `theorem_four` (via the conditional route for all $h \ge 2$), and the unconditional `hm_failure_power` / `hm_obstruction` theorems—is proved directly with zero extra assumptions. All 58 files compile cleanly from a fresh output directory under Lean `4.24.0` with `--trust=0 -DwarningAsError=true`, zero forbidden tokens (including in comments), and all 100 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Paper-only scope (`paper/`):** The deductions of Lemmas A and B from **(V)** live in [modular-boxes](https://github.com/MewBeyond/modular-boxes) and Davidson–Wooley ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1)); the unconditional $`h = 2`$ reference (`BCLZ` Theorem 3(i)) and historical comparisons are on paper.
- **Integrity:** All 63 relative-path SHA-256 entries inside [`lean/certs/files.sha256`](lean/certs/files.sha256) match the release files byte-for-byte.

### Reproducing locally

**Paper (TeX):**

```sh
cd paper
tectonic main.tex
```

**Lean 4 formalization** (requires PowerShell 7.2+, Lean `4.24.0`, and compiled Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
pwsh -NoProfile -File ./verify.ps1 -HashesOnly
pwsh -NoProfile -File ./verify.ps1
```

See [`lean/README.md`](lean/README.md) for the complete statement map and options.

---

## Key references

- P. Vojta, *A more general $`abc`$ conjecture*, Int. Math. Res. Not. 1998, no. 21, 1103–1116 ([arXiv:math/9806171](https://arxiv.org/abs/math/9806171)).
- OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, preprint, December 11, 2026 (`openai/math`, commit `d8a83e95f2784780115951f4e26343f0de305676`, Theorem A).
- M. Davidson and T. D. Wooley, *Bombieri–Lang and small fractional parts of* $`\alpha n^k`$, unrefereed preprint, dated 14 December / posted 15 December 2026 ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1)).
- GPT-6.3 Astra and Gemini 4 Neon, *A large sieve for denominators of small radical* ([radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), commit `1ec99ab1ce9c`) and *Points in boxes on modular curves under the truncated Vojta conjecture* ([modular-boxes](https://github.com/MewBeyond/modular-boxes), commit `30796d77c576`).
- S. Baier, C. C. Corrigan, S. B. Lynch, and L. Zhao, *Clusters of Farey fractions with polynomial denominators and the large sieve*, November 28, 2026 ([arXiv:2611.38704v1](https://arxiv.org/abs/2611.38704v1)).
- K. Halupczok and M. Munsch, *Large sieve estimate for multivariate polynomial moduli and applications*, October 25, 2021 ([arXiv:2110.13257v1](https://arxiv.org/abs/2110.13257v1)).
