# A δ-Free Polylogarithmic Cover-Probability Inequality and 1-Density Universality in Random Graphs and Hypergraphs

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25362255](https://doi.org/10.5281/zenodo.25362255)  
**Source Problem:** [arXiv:2612.11595](https://arxiv.org/abs/2612.11595)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25362255)

We prove a self-contained, δ-free hypergraph cover-probability inequality: for every r-bounded hypergraph F on a finite set V₀ with N = max(2, |⋃_{E ∈ F} E|) active vertices, q > 0, and p ∈ (0, 1) with p ≥ min(30 r, 4 × 10⁵ (ln N)² ln(e r)) q, the p-random subset V_p ⊆ V₀ is independent in F with probability at most exp(-2(-ln(1 - p)) τ_q(F) / (3q)) ≤ exp(-2p τ_q(F) / (3q)), where τ_q(F) is the minimum q-weight of a cover of F. Bypassing container fingerprinting, the proof tracks a hard-core potential through γ-thinning, non-minimal cliff switching, and a two-rule decision tree. Combined with the pre-embedding and fragment-cover lemmas of Campos, Morris, Morris, and Riordan, this resolves their spanning 1-density universality conjecture in G(n, p); paired with self-contained extremal 1-density calculations and first-moment lower bounds, it determines thresholds up to n^(o(1)) for bounded-degree, bipartite, and K_s-free graphs (with strict separation from the Turán ceiling for every s ≥ 4 and even q ≥ 4 at Δ = (s - 2)(q + 1) - 1). Without external preprints, it also yields hypergraph universality, Poisson-rate lower tails, spread large deviations, progress on Question 7.1 of Campos and Samotij, and δ-floor-free containers.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 13 Lean modules (11,406 lines total), including the 142-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (142 lines, SHA-256 `d621cafacde9fd16…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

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
| `OneDensityUniversality.activeVerts` | Active vertex set V_act(F) = ⋃ (E ∈ F) E |
| `OneDensityUniversality.negLogIndep` | Negative log-probability M_p(F) = -ln P(V_p ∈ I(F)) |
| `OneDensityUniversality.expectedBlocked` | Expected blocked vertex count B_ρ(H) |
| `OneDensityUniversality.hcSlack` | Normalized hard-core slack D̃(H, ρ) = B_ρ(H) - M_ρ(H)/(-ln(1 - ρ)) |
| `OneDensityUniversality.polylog_cover_probability_ineq` | Theorem 1.1 (log form: M_p(F) ≥ (2(-ln(1 - p))/(3q)) τ_q(F)) |
| `OneDensityUniversality.polylog_cover_probability_ineq_exp` | Theorem 1.1 (exponential form: P(V_p ∈ I(F)) ≤ exp(-(2p/(3q)) τ_q(F))) |
| `OneDensityUniversality.backward_induction_at_zero` | Proposition 4.1 at i = 0 (multi-sub-step backward induction) |
| `OneDensityUniversality.exists_outer_tree` | Theorem 3.3(a) (2-rule outer decision tree with unit-gain drift) |
| `OneDensityUniversality.outerTree_perEdge_survival_decay` | Theorem 3.3(c) (per-edge survival decay) |
| `OneDensityUniversality.routable_switching_bound` | Lemma 3.1(1) (c-routable switching bound) |
| `OneDensityUniversality.cliff_switching_bound` | Lemma 3.1(2) (non-minimal top-window c-cliff switching bound) |
| `OneDensityUniversality.thin_kl_drift` | Lemma 2.4(2) (universal γ-thinning KL drift) |
| `OneDensityUniversality.parkPham_smallProb_bound` | Lemma 2.3 (uniform-sprinkle small-probability Park–Pham bound) |
| `OneDensityUniversality.smallEdge_uMVT_bound` | Lemma 2.2 (small-edge single-density and u-MVT inequality) |

**Scope:** Comparator independently verified only the conditional spanning 1-density universality theorem `OneDensityUniversality.main_target` (Theorem 1.2(a) / Conjecture 5.1 of arXiv:2612.11595, in `Solution.lean` / `Universality.lean`) against `Challenge.lean` under the explicit Prop hypothesis `CMMRCoverWeightLowerBound` packaging Lemmas 2.9–2.10 of arXiv:2612.11595, using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). The δ-free hypergraph cover-probability inequality of Theorem 1.1 (`OneDensityUniversality.polylog_cover_probability_ineq` and `OneDensityUniversality.polylog_cover_probability_ineq_exp` in `MainCover.lean`, proved unconditionally across `HypergraphBase`, `HardCore`, `SmallEdge`, `ParkPham`, `Thinning`, `CliffSwitching`, `OuterTree`, `BackwardInd`, and `MainCover`) is a Lean-proved ingredient used in the proof of `OneDensityUniversality.main_target` and verified by `lake build` and `leanchecker` (not separately listed in `comparator.json`). Outside the Lean archive, `RESEARCH_NOTE.pdf` proves Theorem 1.2(b)—whose spanning universality upper bounds inherit Lemmas 2.9–2.10 of arXiv:2612.11595 through Theorem 1.2(a), while its extremal 1-density calculations (including the K_r-free characterization and strict separation from the Turán ceiling for every r ≥ 4 and every even q ≥ 4 at Δ = (r - 2)(q + 1) - 1) and first-moment lower bounds are self-contained—together with Corollaries 1.3–1.5 and Proposition 8.1, which are proved from first principles.

**Mechanization boundary:** Comparator (`comparator.json`) independently compares only `OneDensityUniversality.main_target` against `Challenge.lean`, establishing Theorem 1.2(a) (Conjecture 5.1 of Campos–Morris–Morris–Riordan, arXiv:2612.11595) conditional solely on the explicit hypothesis `CMMRCoverWeightLowerBound` packaging Lemmas 2.9 and 2.10 of arXiv:2612.11595, with only the three standard Lean axioms. Theorem 1.1 (`OneDensityUniversality.polylog_cover_probability_ineq` and `OneDensityUniversality.polylog_cover_probability_ineq_exp` in `MainCover.lean`) is an unconditional Lean-proved ingredient used inside the proof of `OneDensityUniversality.main_target` (checked by Lean's kernel via `lake build` and `leanchecker`, not separately targeted by `comparator.json`). Outside the Lean archive, `RESEARCH_NOTE.pdf` proves the sharp spanning specializations of Theorem 1.2(b)—whose universality upper bounds apply Theorem 1.2(a) and therefore inherit the pre-embedding and fragment-cover lemmas (Lemmas 2.9–2.10 of arXiv:2612.11595), while its extremal 1-density calculations (including the K_r-free 1-density characterization and strict separation from the Turán ceiling for every r ≥ 4 and every even q ≥ 4 at Δ = (r - 2)(q + 1) - 1, with unique minimal counterexample (4, 9)) and first-moment lower bounds are proved directly from first principles—as well as Corollaries 1.3–1.5 (hypergraph universality, lower tails, spread large deviations, and Question 7.1) and Proposition 8.1 (linear-in-K_* containers), which are proved completely from first principles without external preprints.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — `OneDensityUniversality.main_target` (conditional on `CMMRCoverWeightLowerBound`) independently verified against `Challenge.lean` via `lake comparator --paranoid`, and all proof modules (including the Lean-proved cover-probability ingredient `OneDensityUniversality.polylog_cover_probability_ineq` in `MainCover.lean`) verified with `lake build` and `leanchecker` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=13 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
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
| [`BackwardInd.lean`](BackwardInd.lean), [`CliffSwitching.lean`](CliffSwitching.lean), [`HardCore.lean`](HardCore.lean), [`HypergraphBase.lean`](HypergraphBase.lean), [`MainCover.lean`](MainCover.lean), [`OuterTree.lean`](OuterTree.lean), +4 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_campos_morris_2612_11595_c4ab4903e,
  author       = {Linh V. H. Le},
  title        = {A δ-Free Polylogarithmic Cover-Probability Inequality and 1-Density Universality in Random Graphs and Hypergraphs},
  year         = {2026},
  doi          = {10.5281/zenodo.25362255},
  url          = {https://doi.org/10.5281/zenodo.25362255}
}
```
