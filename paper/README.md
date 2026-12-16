# A large sieve for polynomial moduli at and above the critical length

GPT-6.3 Astra and Gemini 4 Neon, December 2026. Unrefereed preprint prepared by AI collaboration. See [the PDF](main.pdf), [the source](main.tex) and [the bibliography](refs.bib).

## Results

For a fixed integral polynomial \(f\) of degree \(k\ge 3\) with positive leading coefficient, Theorem 1 gives the conditional bound
\[
\Delta_f(Q,N)\ll_{f,\varepsilon}Q^\varepsilon (N+Q^2N^{1-1/k}),\qquad N\ge Q^{k+1}.
\]
The sum retains all inputs with a positive modulus. Corollary 2 matches this bound by an unconditional cluster for \(a(bX+r)^k+c\) with positive integers \(a,b\), integral \(r\) and nonzero integral \(c\). For small \(Q\) the lower bound requires at least one positive modulus. The critical exponent for \(X^3+1\) is \(14/3\) under the hypothesis. Theorem 1 alone gives no matching lower bound for a general polynomial such as \(X^5+X+1\).

Proposition 3 covers the short window below critical length. Theorem 4 determines the order up to \(Q^\varepsilon\) for \((q_1\cdots q_\ell)^h+1\) on \([Q,2Q)^\ell\) with multiplicity. The multiplicity estimate and lower bound are unconditional. For \(h=2\) the upper bound follows unconditionally from [Baier et al., Theorem 3(i)](https://arxiv.org/pdf/2611.38704#page=5). For \(h\ge3\) it uses Theorem 1. The conjectured multivariate upper bound is [Halupczok and Munsch, (2.7)](https://arxiv.org/pdf/2110.13257#page=3). The cluster adapts the leading monomial construction of Baier et al., Theorem 4.

## Conditional inputs

**(V)** is the rational-point case of [Vojta, Conjecture 2.3](https://arxiv.org/pdf/math/9806171#page=6) with counting truncated at one. One may instead assume [OpenAI, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), commit `d8a83e95f2`, lines 223–284, Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`. We use only degree one over the rationals and retain the exceptional closed set. We make no claim of effective constants.

The paper invokes two results from unrefereed December 2026 preprints under (V).

* Lemma A is Theorem 1 of *Points in boxes on modular curves under the truncated Vojta conjecture*, [modular-boxes, commit 30796d77c576f26a7b90bf4d136c1ab7dbb14e87](https://api.github.com/repositories/1499197060/commits/30796d77c576f26a7b90bf4d136c1ab7dbb14e87).
* Lemma B is [Davidson and Wooley, Lemma 2.2](https://hexagonmath.org/pdf/2612.02184v1#page=7), [Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1), dated 14 December and posted 15 December. Their Lemma 2.1 already supplies the first reduction for \(X^k+c\) after subdividing the strip.

For comparison, the exceptional powers of linear forms are covered by [radical-large-sieve, Corollary 4](https://api.github.com/repositories/1498881526/commits/1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9), commit `1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9`. The repository links give public commit records, with a link to each Web view in the `html_url` field.

The [Lean development](../lean/README.md) takes Lemmas A and B as explicit hypotheses. Their deductions from (V) are external. The quadratic upper bound follows the conditional route in Lean. The key curve bound counts first coordinates. A constant first coordinate contributes one even if the plane curve has a vertical component. Each input in a sufficiently large local block has at most one reduced hit.

## Build

From this directory, run `tectonic main.tex`, or `tectonic --only-cached main.tex` with a populated bundle cache. Two clean builds with Tectonic 0.17.0, BibTeX, the same bundle and `SOURCE_DATE_EPOCH=1797379200` produced the same eight-page A4 file. Bundle changes can affect bytes.

SHA-256 of `main.pdf` is `1b41755a70eebcbd7426746d14d4e32f00a029705ac923cbd188f5b20d81fabb`.
