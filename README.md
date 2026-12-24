# A δ-Free Cover-Probability Inequality and Spanning 1-Density Universality in Random Graphs

[![Palomar Verified (PALOMAR-2026-12-20-000168)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000168&version=3) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-20-000168](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000168&version=3)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25362255](https://doi.org/10.5281/zenodo.25362255)  
**Source Problem:** [arXiv:2612.11595](https://arxiv.org/abs/2612.11595)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000168&version=3)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25362255)

We prove a self-contained, δ-free hypergraph cover-probability inequality localized to the 2-section connected components of the minimal antichain F₀ := Min(F), parameterized by maximum component size N_cc, rank r₀, degree Δ₀, and local-degree scale X_cc. Setting K_*(F₀) to the minimum of 5 r₀, 6,500 (ln N_cc) ln(e r₀), 1,800 Δ₀ ln(e r₀ Δ₀), and 20,000 X_cc, with minimum q-cover weight τ_q(F), whenever p ≥ K_*(F₀) q or min(p, 1/(2Δ₀)) ≥ 900 ln(e r₀ Δ₀) q, the p-random subset V_p ⊆ V₀ avoids F with probability at most (1 - p)^(2 τ_q(F) / (3q)), improving to the sharp asymptotic prefactor 1 - ε under a stronger ε-dependent threshold multiplier. A filtration-free finite-tree recursion tracks zero-drift hard-core slack via γ-thinning, cliff switching, and Harris thinning. Combined with lemmas of Campos, Morris, Morris, and Riordan, this resolves their spanning 1-density universality conjecture in G(n, p), gives sharp bounded-degree and bipartite spanning thresholds, and yields spread large deviations and δ-floor-free linear-in-K_* hypergraph containers.

- **Conditional.** `OneDensityUniversality.main_target` takes one explicit `Prop` hypothesis ([`CMMRCoverWeightLowerBound`](Challenge.lean#L102)) defined in [`Challenge.lean`](Challenge.lean), assumed rather than proved (see [Trust base](#trust-base)).
- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 17 Lean modules (20,152 lines total), including the 142-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (142 lines, SHA-256 `d621cafacde9fd16…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks the proof modules. The checked theorem is an implication: `OneDensityUniversality.main_target` takes the explicit hypothesis [`CMMRCoverWeightLowerBound`](Challenge.lean#L102) as a `Prop` argument, and Lean's kernel checks only that it implies the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that this exact Lean formulation is true (for example, that it follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

| declaration | role | module |
|---|---|---|
| `OneDensityUniversality.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `OneDensityUniversality.main_target` | Theorem 1.2(a) (Conjecture 5.1 of arXiv:2612.11595) |
| `OneDensityUniversality.CMMRCoverWeightLowerBound` | Combined hypothesis of Lemmas 2.9 and 2.10 of arXiv:2612.11595 |
| `OneDensityUniversality.UniversalFor` | G is universal for all n-vertex simple graphs H with Δ(H) ≤ Δ and m₁(H) ≤ λ |
| `OneDensityUniversality.HasOneDensityLE` | m₁(H) ≤ λ |
| `OneDensityUniversality.MaxDegreeLE` | Δ(H) ≤ Δ |
| `OneDensityUniversality.fragmentHypergraph` | Fragment hypergraph F_H(G) = {E(H') \ E(G) : H' ≅ H} |
| `OneDensityUniversality.IsCover` | Hypergraph cover C of F |
| `OneDensityUniversality.coverWeight` | q-weight w_q(C) = Σ (S ∈ C) q^|S| |
| `OneDensityUniversality.minCoverWeight` | Minimum integral cover weight τ_q(F) |
| `OneDensityUniversality.negLogIndep` | Negative log-probability M_p(F) = -ln P(V_p ∈ I(F)) |
| `OneDensityUniversality.expectedBlocked` | Expected blocked vertex count B_ρ(H) |
| `OneDensityUniversality.hcSlack` | Normalized hard-core slack D̃(H, ρ) = B_ρ(H) - M_ρ(H)/(-ln(1 - ρ)) |
| `OneDensityUniversality.hcUnnormSlack` | Unnormalized hard-core KL slack D(H, ρ) = (-ln(1 - ρ)) B_ρ(H) - M_ρ(H) |
| `OneDensityUniversality.components` | 2-section connected components {F_{0, α}} of F₀ |
| `OneDensityUniversality.maxCompVerts` | Maximum component vertex count N_cc |
| `OneDensityUniversality.maxCompEdges` | Maximum component edge count M_cc |
| `OneDensityUniversality.localDegScale` | Component-localized local-degree scale X_cc |
| `OneDensityUniversality.unifiedThresholdMult` | Unified threshold multiplier K_*(F₀) |
| `OneDensityUniversality.unifiedThresholdMultEps` | ε-dependent threshold multiplier in Theorem 1.1(b) |
| `OneDensityUniversality.cover_probability_ineq_a` | Theorem 1.1(a) (full 4-regime + Harris log form) |
| `OneDensityUniversality.cover_probability_ineq_a_exp` | Theorem 1.1(a) (exponential form: P(V_p ∈ I(F)) ≤ exp(-(2p/(3q)) τ_q(F))) |
| `OneDensityUniversality.cover_probability_ineq_b` | Theorem 1.1(b) (exact asymptotic prefactor c_* = 1 with polynomial C(ε)) |
| `OneDensityUniversality.harris_thinning_bound` | Proposition 4.1 (single-window filtration-free Harris-thinning single-log bound) |
| `OneDensityUniversality.abel_stall_lemma` | Lemma 4.2 (Abel-summation stall lemma) |
| `OneDensityUniversality.backward_global_bound` | Proposition 4.3(a) (filtration-free finite-tree global vertex-count regime) |
| `OneDensityUniversality.backward_local_bound` | Proposition 4.3(b) (filtration-free finite-tree local-degree / edge-count regime) |
| `OneDensityUniversality.exists_outer_tree` | Theorem 3.3 (2-rule outer decision tree) |
| `OneDensityUniversality.outerTree_drift_unnorm` | Theorem 3.3(a) (exact unit-gain unnormalized potential drift) |
| `OneDensityUniversality.outerTree_perEdge_survival_decay` | Theorem 3.3(c) (exponential per-edge survival decay) |
| `OneDensityUniversality.unified_cliff_switching_bound` | Lemma 3.1 (local-degree unified cliff switching bound) |
| `OneDensityUniversality.uniform_c_badness` | Lemma 3.2 (uniform c-badness of all large proper subsets) |
| `OneDensityUniversality.thin_unnorm_kl_zero_drift` | Lemma 2.4(2) (zero-drift exact γ-thinning inequality) |
| `OneDensityUniversality.parkPham_sprinkle_bound_part2` | Lemma 2.3 (single-log Park–Pham sprinkle bound) |
| `OneDensityUniversality.smallEdge_halved_bound` | Lemma 2.2(2) (small-edge u-MVT inequality and integer-optimal 5 r₀) |
| `OneDensityUniversality.hcMarg_harris_half_lower_bound` | Lemma 2.1(4) (Harris hard-core marginal lower bound for ρ < 1/(2Δ₀)) |

**Scope:** Comparator independently verified OneDensityUniversality.main_target (Theorem 1.2(a) / Conjecture 5.1 of arXiv:2612.11595, in Solution.lean / Universality.lean) against Challenge.lean under the explicit Prop hypothesis CMMRCoverWeightLowerBound packaging Lemmas 2.9–2.10 of arXiv:2612.11595, using only the three standard Lean axioms (propext, Quot.sound, Classical.choice). Within the same verified Lean archive (checked by lake build and leanchecker, not separately listed in comparator.json), all of Sections 2–4—including the full four-regime component-localized Theorem 1.1(a) (OneDensityUniversality.cover_probability_ineq_a, cover_probability_ineq_a_exp, cover_probability_ineq_global_exp in MainCover.lean) and the (1 - ε) sharp-prefactor inequality of Theorem 1.1(b) (OneDensityUniversality.cover_probability_ineq_b in MainCover.lean), built unconditionally across HypergraphBase, HardCore, Components, SmallEdge, ParkPham, Thinning, CliffSwitching, OuterTree, HarrisThinning, BackwardCore, BackwardGlobal, BackwardLocal, and MainCover—are proved with zero custom axioms. Outside the Lean archive, RESEARCH_NOTE.pdf proves the c_* = 1 sharpness examples of Theorem 1.1(b) (§4.4), Theorem 1.2(b) (whose spanning universality upper bounds inherit Lemmas 2.9–2.10 of arXiv:2612.11595 through Theorem 1.2(a), while the first-moment lower bounds are self-contained), Corollary 1.3 (spread large deviations), and Proposition 6.1 (component-localized linear-in-K_*(H₀) containers) from first principles without external preprints.

**Mechanization boundary:** Comparator (comparator.json) independently compares OneDensityUniversality.main_target against Challenge.lean, verifying Theorem 1.2(a) (Conjecture 5.1 of Campos–Morris–Morris–Riordan, arXiv:2612.11595) conditional solely on the explicit hypothesis CMMRCoverWeightLowerBound packaging Lemmas 2.9–2.10 of arXiv:2612.11595, using only the three standard Lean axioms. Within the same Lean archive (verified by lake build and leanchecker, not separately targeted by comparator.json), all of Sections 2–4—including the full four-regime component-localized Theorem 1.1(a) (OneDensityUniversality.cover_probability_ineq_a in MainCover.lean) and the (1 - ε) sharp-prefactor inequality of Theorem 1.1(b) (OneDensityUniversality.cover_probability_ineq_b in MainCover.lean)—are proved unconditionally with zero custom axioms. Outside the Lean archive, RESEARCH_NOTE.pdf proves the c_* = 1 sharpness examples (Theorem 1.1(b) / §4.4), Theorem 1.2(b) (upper bounds via Theorem 1.2(a); first-moment lower bounds self-contained), Corollary 1.3 (spread large deviations), and Proposition 6.1 (component-localized linear-in-K_*(H₀) containers), all from first principles without external preprints.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-20-000168`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000168&version=3). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=17 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `d621cafacde9fd16…`, `Defs.lean` `9f4a36ba26ac485f…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e
cd campos-morris-2612-11595-c4ab4903e
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms OneDensityUniversality.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BackwardCore.lean`](BackwardCore.lean), [`BackwardGlobal.lean`](BackwardGlobal.lean), [`BackwardLocal.lean`](BackwardLocal.lean), [`CliffSwitching.lean`](CliffSwitching.lean), [`Components.lean`](Components.lean), [`HardCore.lean`](HardCore.lean), +8 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses;
- for an unconditional reading only: the truth of the explicit hypothesis [`CMMRCoverWeightLowerBound`](Challenge.lean#L102) as formulated in [`Challenge.lean`](Challenge.lean).

All proof modules are compiled from source and checked by Lean's kernel.

**Conditional result.** The checked theorem is an implication: `OneDensityUniversality.main_target` takes the explicit hypothesis [`CMMRCoverWeightLowerBound`](Challenge.lean#L102) as a `Prop` argument, and Lean's kernel checks only that it implies the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that this exact Lean formulation is true (for example, that it follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_campos_morris_2612_11595_c4ab4903e,
  author       = {Linh V. H. Le},
  title        = {A δ-Free Cover-Probability Inequality and Spanning 1-Density Universality in Random Graphs},
  year         = {2026},
  doi          = {10.5281/zenodo.25362255},
  url          = {https://doi.org/10.5281/zenodo.25362255}
}
```
