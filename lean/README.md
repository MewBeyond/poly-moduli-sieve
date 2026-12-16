# Polynomial moduli at and above the critical length

This directory verifies the deductions in the [paper](../paper/main.pdf) with Lean 4.24.0 and Mathlib v4.24.0. [Check.lean](Check.lean) prints the defining objects, the types of 100 selected results and their exact kernel dependencies. The recorded output is in [logs/verify.log](logs/verify.log).

## Scope and assumptions

The conditional theorems take two propositions as explicit arguments. Both are defined in [Definitions.lean](ModularBoxes/Definitions.lean). The definitions, [equivalence proofs](ModularBoxes/Interfaces.lean) and [nonempty instances](ModularBoxes/Witness.lean) are the corresponding files from [modular-boxes at 30796d77c576f26a7b90bf4d136c1ab7dbb14e87](https://api.github.com/repositories/1499197060/commits/30796d77c576f26a7b90bf4d136c1ab7dbb14e87).

* `TwoDimVojtaReduction` is Lemma A, Theorem 1 of that companion preprint. It yields a bounded-degree rational equation. Its height need not be controlled. `reduction_interface_exact` gives a pointwise formulation with the actual radical and real quotient. `reduction_witness` exhibits an admissible point with a strict inequality.
* `CurveIntegralParametrisation` is Lemma B, [Davidson and Wooley, Lemma 2.2, page 7](https://hexagonmath.org/pdf/2612.02184v1#page=7). Its parameter height exponent precedes the choice of loss. `curve_interface_exact` gives the set formulation with exact images and a rational inverse on the component. `curve_witness` supplies a two-point parameterised piece.

The witnesses verify concrete instances of the hypotheses. The two full geometric statements remain external results from unrefereed December 2026 preprints. Their common hypothesis (V) is the rational-point case of [Vojta, Conjecture 2.3](https://arxiv.org/pdf/math/9806171#page=6), with counting truncated at one. The paper also describes the alternative assumption [OpenAI, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), commit `d8a83e95f2`, lines 223–284, Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`. No implication from (V) or from Theorem A to either input is asserted within Lean. Neither input is registered as a kernel axiom. All upper bounds here use the indicated arguments, including the degree-two case. For degree two the paper gives the separate unconditional literature route via [Baier et al., Theorem 3(i)](https://arxiv.org/pdf/2611.38704#page=5).

## Finding a result

The new statements are in namespace `PolySieve`. A dash in the last column means the proof uses no geometric input.

| Statement | Entry point | Geometric input |
| --- | --- | --- |
| Critical values, separability, resultant and both divisibilities | [`critical_values`](PolySieve/Pullback.lean) | — |
| Radical budget and the two partial derivatives | [`CriticalData.rad_bound`, `gcd_res`](PolySieve/RadicalBudget.lean), [`test_hit`](PolySieve/Form.lean) | — |
| Degree comparison on a parameterised curve | [`weight_rigidity`](PolySieve/Rigidity.lean) | — |
| Bound for the first projection and injective subsets | [`weighted_projection`](PolySieve/Projection.lean) | B |
| Local boxes and frequency counts | [`eventual_box`](PolySieve/BoxCount.lean), [`dyadic_bound`](PolySieve/Dyadic.lean), [`cluster_bound`](PolySieve/GlobalCount.lean) | A, B |
| Theorem 1, supremum and all coefficient vectors | [`theorem_one`](PolySieve/Order.lean) | A, B |
| Corollary 2, shifted powers | [`shifted_lower`, `small_shift_example`](PolySieve/Corollary.lean), [`cubic_lower`](PolySieve/Cubic.lean) | — |
| Matched order and $14/3$ logarithmic limit | [`corollary_two`](PolySieve/Corollary.lean), [`cubic_limit`](PolySieve/Cubic.lean) | A, B |
| Proposition 3, including the endpoint | [`proposition_three`](PolySieve/CriticalLength.lean) | A, B |
| Theorem 4, polynomial, box, multiplicity and lower bound | [`companion_degree`](PolySieve/ProductPolynomial.lean), [`rStar_exact`](PolySieve/Products.lean), [`multiplicity`](PolySieve/Multiplicity.lean), [`box_lower`](PolySieve/BoxLower.lean) | — |
| Theorem 4, upper and combined bounds | [`box_upper`](PolySieve/BoxUpper.lean), [`theorem_four`](PolySieve/Box.lean) | A, B |
| Failure of [Halupczok and Munsch (2.7)](https://arxiv.org/pdf/2110.13257#page=3) | [`critical_excess`](PolySieve/Excess.lean), [`hm_failure_power`, `hm_obstruction`](PolySieve/Obstruction.lean) | — |

### Correspondence with the paper

* `CriticalData` records $cD(f)=f'J_0$, $D(f)\mid bJ_0^k$, primitivity, the exact complex critical values and the nonzero determinant for $D,D'$. Separability of the integral polynomials is taken after mapping to the rationals. The proof of `pullback_rat` precedes denominator clearing.
* The first index of `bcoeff` is the exponent of the input $q$. A nonconstant first coordinate in a polynomial piece forces the second degree to be at least $k$ times the first. Constant first coordinates contribute one projected value even on vertical components. The application obtains injectivity from `numerator_unique`. In [Change.lean](PolySieve/Change.lean) the invertible change is evaluated over the complex field. Keeping the nonzero scalar denominator gives the same zero set as clearing it.
* `inputs` uses the floor of the real cutoff and retains all positive values with multiplicity. [Sieve.lean](PolySieve/Sieve.lean) identifies the interval, phase and energy and proves that the ratios are nonempty and bounded above for positive length. `delta` and `boxDelta` are actual suprema. Sampling partitions $(0,1]$ into ordinary intervals. [Padding.lean](PolySieve/Padding.lean) proves monotonicity by zero extension. The dyadic estimates use the scale $1+Q^2/N^{1/k}$ throughout and sum a geometric series.
* Theorem 1 works in Lean for every degree at least two, retaining only positive moduli. For a shifted power the two-sided statement assumes a positive modulus occurs. `shifted_eventual_input` proves this for all sufficiently large cutoffs. The positive-input proviso cannot be dropped for all small cutoffs. No matching lower bound is claimed for an arbitrary polynomial.
* `box_iff` uses ordered tuples in $[Q,2Q)^\ell$. [`box_definition`](PolySieve/Box.lean) proves equivalence with a supremum over positive shifts. The cluster uses the exact ceiling of $(16N/Q^{h\ell})^{1/(h\ell)}$. When the step exceeds $Q/2$, `lower_from_steps` uses the single-frequency estimate. For the upper bound $2^{h\ell+\ell}N$ is already an integer. At the rounded critical length, `hm_failure_power` excludes even a multiplier $K(QN)^\delta$ for each fixed $K>0$ and $0<\delta<\ell(1-1/h)/(h\ell+\ell+1)$.

## Replaying the verification

Use PowerShell 7.2 or later, the pinned Lean compiler and a built Mathlib v4.24.0 including its dependencies. From this directory, with the dependency-only `LEAN_PATH` from that environment, run

```powershell
pwsh -NoProfile -File ./verify.ps1 -HashesOnly
pwsh -NoProfile -File ./verify.ps1
```

The digest check needs only PowerShell. A replay can also be launched with `lake env pwsh` from a separate Mathlib project, giving the path to this script. The optional `-LeanExe` and `-LibrarySearchPath` parameters select an executable and a platform-separated dependency path. Keep builds of all three local module trees off that path.

The script inventories the release tree, scans every Lean source including comments, creates a fresh directory under the sibling `work` directory and compiles in dependency order with `--trust=0 -DwarningAsError=true`. It verifies that each of the 100 kernel reports lists exactly `[propext, Classical.choice, Quot.sound]` and that the inputs are unchanged. Default mode compares a new log byte for byte with [the reference](logs/verify.log) and leaves this directory unchanged. Use `-Refresh` only to regenerate the reference log and [relative SHA-256 manifest](certs/files.sha256) after an intentional source update. The manifest covers all files in this directory except itself. Together with the compiler and Mathlib, the given geometric statements remain part of the trust boundary.

## Source provenance

The `ModularBoxes` tree reuses the companion interfaces, witnesses and selected elementary counting lemmas. The `Radical` tree adapts lattice reduction and the analytic sampling proof from [radical-large-sieve at 1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9](https://api.github.com/repositories/1498881526/commits/1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9). Its earlier sieve theorem is not an input. The interval identities in `Sieve.lean` also follow that project. The commit records link to public Web views through their `html_url` fields.
