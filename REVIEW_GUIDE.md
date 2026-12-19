# Review guide: A δ-Free Polylogarithmic Cover-Probability Inequality and 1-Density Universality in Random Graphs and Hypergraphs

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25362255](https://doi.org/10.5281/zenodo.25362255)
- **Source problem:** [arXiv:2612.11595](https://arxiv.org/abs/2612.11595)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 142 | `d621cafacde9fd16fbf5315bc20c370431e9faa6c2b963fc69041342a00eef71` |
| [`Defs.lean`](Defs.lean) | 105 | `9f4a36ba26ac485fc6f59186cb7b3d4fd1205a38c007b8cef796f837ecfa9440` |
| [`comparator.json`](comparator.json) | 12 | `2d1cdccc60fbca4eaf1b27bc2200c77262afc847e268936f742b6945b9df0dc0` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `OneDensityUniversality.main_target`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Card
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Spanning 1-Density Universality in Random Graphs

Formalization of Conjecture 5.1 (`\label{conj:1dens}`) from:
- Marcelo Campos, Patrick Morris, Robert Morris, and Oliver Riordan,
  *Universality in random graphs via containers*, arXiv:2612.11595 (December 2026).

Following the specification for this problem, Lemmas 2.9 (`\label{preembed}`) and 2.10
(`\label{cover}`) of Campos–Morris–Morris–Riordan (arXiv:2612.11595) are packaged together
as a single explicit hypothesis `CMMRCoverWeightLowerBound` (zero custom axioms), rather than
re-formalizing Sections 3–4 of arXiv:2612.11595.

## Notation Dictionary
- `CompleteEdge n`: the edge set $E(K_n)$ of unordered non-diagonal pairs in `Fin n`.
- `MaxDegreeLE H Δ`: $\Delta(H) \le \Delta$, i.e., every vertex of $H$ has degree at most $\Delta$.
- `HasOneDensityLE H lam`: $m_1(H) \le \lambda$, i.e., $e(F)/(v(F)-1) \le \lambda$ for every
  subgraph $F \subset H$ with $v(F) \ge 2$.
- `UniversalFor G Δ lam`: $G$ contains a copy of every $n$-vertex graph $H$ with
  $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$.
- `InCMMRFamily H Δ p m ε`: membership $H \in \mathcal{H}$ from Definition 2.4 (`\label{def:cH}`)
  of arXiv:2612.11595, where $\omega = n^\varepsilon$.
- `fragmentHypergraph H G`: the fragment hypergraph
  $\mathcal{F}_H(G) = \{ E(H') \setminus E(G) : H' \cong H \}$ on $E(K_n)$.
- `IsCover 𝒞 ℱ`: every hyperedge $E \in \mathcal{F}$ contains a non-empty hyperedge $C \in \mathcal{C}$.
- `coverWeight q 𝒞`: the $q$-weight $w_q(\mathcal{C}) = \sum_{C \in \mathcal{C}} q^{|C|}$.
- `CMMRCoverWeightLowerBound`: combined statement of Lemmas 2.9 and 2.10 of arXiv:2612.11595.
-/

@[expose] public section

namespace OneDensityUniversality

/-- The edge set $E(K_n)$ of the complete graph on `Fin n`, represented as unordered
non-diagonal pairs of vertices. -/
abbrev CompleteEdge (n : ℕ) : Type :=
  {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- `MaxDegreeLE H Δ` holds when every vertex of the graph `H` on `Fin n` has degree at most `Δ`,
i.e., $\Delta(H) \le \Delta$. -/
def MaxDegreeLE {n : ℕ} (H : SimpleGraph (Fin n)) (Δ : ℕ) : Prop :=
  ∀ v : Fin n, (H.neighborSet v).ncard ≤ Δ

/-- `HasOneDensityLE H lam` holds when the $1$-density of `H` is at most `lam`, i.e.,
$e(F) / (v(F) - 1) \le \lambda$ for every subgraph $F \subset H$ with $v(F) \ge 2$. -/
def HasOneDensityLE {n : ℕ} (H : SimpleGraph (Fin n)) (lam : ℝ) : Prop :=
  ∀ F : H.Subgraph, 2 ≤ F.verts.ncard →
    (F.edgeSet.ncard : ℝ) / ((F.verts.ncard : ℝ) - 1) ≤ lam

/-- `UniversalFor G Δ lam` holds when `G` contains a copy of every $n$-vertex simple graph `H`
with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$. -/
def UniversalFor {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (lam : ℝ) : Prop :=
  ∀ H : SimpleGraph (Fin n), MaxDegreeLE H Δ → HasOneDensityLE H lam →
    SimpleGraph.IsContained H G

/-- Membership in the family $\mathcal{H}$ from Definition 2.4 (`\label{def:cH}`) of
Campos–Morris–Morris–Riordan (arXiv:2612.11595): $\Delta(H) \le \Delta$ and
$n^{v(F)} p^{e(F)} \ge \omega^{8 e(F)} m$ for every subgraph $F \subset H$ with $e(F) \ge 1$,
where $\omega = n^\varepsilon$. -/
def InCMMRFamily {n : ℕ} (H : SimpleGraph (Fin n)) (Δ : ℕ) (p m ε : ℝ) : Prop :=
  MaxDegreeLE H Δ ∧
  ∀ F : H.Subgraph, 1 ≤ F.edgeSet.ncard →
    ((n : ℝ) ^ ε) ^ (8 * F.edgeSet.ncard) * m ≤
      (n : ℝ) ^ F.verts.ncard * p ^ F.edgeSet.ncard

/-- The hypergraph of fragments $\mathcal{F}_H(G) = \{ E(H') \setminus E(G) : H' \cong H \}$
on vertex set $E(K_n)$, where $H'$ ranges over all isomorphic copies of `H` on `Fin n`. -/
noncomputable def fragmentHypergraph {n : ℕ} (H G : SimpleGraph (Fin n)) :
    Finset (Finset (CompleteEdge n)) :=
  open Classical in
  Finset.univ.image fun σ : Equiv.Perm (Fin n) =>
    Finset.univ.filter fun e : CompleteEdge n =>
      Sym2.map σ.symm e.1 ∈ H.edgeSet ∧ e.1 ∉ G.edgeSet

/-- `IsCover 𝒞 ℱ` holds when every hyperedge `E ∈ ℱ` contains a non-empty hyperedge `C ∈ 𝒞`
(Section 2.1 of arXiv:2612.11595). -/
def IsCover {α : Type*} (𝒞 ℱ : Finset (Finset α)) : Prop :=
  ∀ E ∈ ℱ, ∃ C ∈ 𝒞, C.Nonempty ∧ C ⊆ E

/-- The $q$-weight $w_q(\mathcal{C}) = \sum_{C \in \mathcal{C}} q^{|C|}$ of a finite hypergraph
`𝒞` (equation `\eqref{def:wq}` of arXiv:2612.11595). -/
def coverWeight {α : Type*} (q : ℝ) (𝒞 : Finset (Finset α)) : ℝ :=
  ∑ C ∈ 𝒞, q ^ C.card

/-- Combined statement of Lemmas 2.9 (`\label{preembed}`) and 2.10 (`\label{cover}`) of
Campos–Morris–Morris–Riordan (arXiv:2612.11595): for fixed $\Delta \ge 2$ and
$0 < \varepsilon \le 1$, and sequences $p(n) \in (0, 1]$ with $p(n) \to 0$,
$n \le m(n) = o(n^2)$, and $0 \le \delta(n) \to 0$, with high probability $G \sim G(n, p(n))$
satisfies $w_q(\mathcal{C}) \ge \delta(n) m(n)$ for every $H \in \mathcal{H}$ and every cover
$\mathcal{C}$ of $\mathcal{F}_H(G)$, where $q = n^{-6\varepsilon} p(n)$. -/
def CMMRCoverWeightLowerBound : Prop :=
  ∀ (Δ : ℕ) (_ : 2 ≤ Δ) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
    (p : ℕ → unitInterval)
    (_ : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < (p n : ℝ))
    (_ : Filter.Tendsto (fun n : ℕ => (p n : ℝ)) Filter.atTop (nhds 0))
    (m : ℕ → ℝ)
    (_ : ∀ᶠ (n : ℕ) in Filter.atTop, (n : ℝ) ≤ m n)
    (_ : Filter.Tendsto (fun n : ℕ => m n / ((n : ℝ) ^ 2)) Filter.atTop (nhds 0))
    (δ : ℕ → ℝ)
    (_ : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ δ n)
    (_ : Filter.Tendsto δ Filter.atTop (nhds 0)),
    Filter.Tendsto
      (fun n : ℕ =>
        SimpleGraph.binomialRandom (Fin n) (p n)
          {G : SimpleGraph (Fin n) |
            ∀ H : SimpleGraph (Fin n),
              InCMMRFamily H Δ (p n : ℝ) (m n) ε →
              ∀ 𝒞 : Finset (Finset (CompleteEdge n)),
                IsCover 𝒞 (fragmentHypergraph H G) →
                δ n * m n ≤ coverWeight ((p n : ℝ) / ((n : ℝ) ^ ε) ^ 6) 𝒞})
      Filter.atTop (nhds 1)

/-- Conjecture 5.1 (`\label{conj:1dens}`) of Campos–Morris–Morris–Riordan (arXiv:2612.11595),
conditional on the explicit hypothesis `CMMRCoverWeightLowerBound` packaging Lemmas 2.9–2.10:
for fixed $\Delta \ge 2$, $\lambda \ge 1$, and $\varepsilon > 0$, if
$p(n) \ge \min(1, n^{-1/\lambda + \varepsilon})$ for all sufficiently large $n$, then with high
probability $G(n, p(n))$ contains every $n$-vertex graph $H$ with $\Delta(H) \le \Delta$ and
$m_1(H) \le \lambda$. -/
theorem main_target
    (hCMMR : CMMRCoverWeightLowerBound)
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (lam : ℝ) (hlam : 1 ≤ lam) (ε : ℝ) (hε : 0 < ε)
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ (n : ℕ) in Filter.atTop, min (1 : ℝ) ((n : ℝ) ^ (-(1 / lam) + ε)) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ =>
        SimpleGraph.binomialRandom (Fin n) (p n)
          {G : SimpleGraph (Fin n) | UniversalFor G Δ lam})
      Filter.atTop (nhds 1) := by
  sorry

end OneDensityUniversality
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Comparator independently verified only the conditional spanning 1-density universality theorem `OneDensityUniversality.main_target` (Theorem 1.2(a) / Conjecture 5.1 of arXiv:2612.11595, in `Solution.lean` / `Universality.lean`) against `Challenge.lean` under the explicit Prop hypothesis `CMMRCoverWeightLowerBound` packaging Lemmas 2.9–2.10 of arXiv:2612.11595, using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). The δ-free hypergraph cover-probability inequality of Theorem 1.1 (`OneDensityUniversality.polylog_cover_probability_ineq` and `OneDensityUniversality.polylog_cover_probability_ineq_exp` in `MainCover.lean`, proved unconditionally across `HypergraphBase`, `HardCore`, `SmallEdge`, `ParkPham`, `Thinning`, `CliffSwitching`, `OuterTree`, `BackwardInd`, and `MainCover`) is a Lean-proved ingredient used in the proof of `OneDensityUniversality.main_target` and verified by `lake build` and `leanchecker` (not separately listed in `comparator.json`). Outside the Lean archive, `RESEARCH_NOTE.pdf` proves Theorem 1.2(b)—whose spanning universality upper bounds inherit Lemmas 2.9–2.10 of arXiv:2612.11595 through Theorem 1.2(a), while its extremal 1-density calculations (including the K_r-free characterization and strict separation from the Turán ceiling for every r ≥ 4 and every even q ≥ 4 at Δ = (r - 2)(q + 1) - 1) and first-moment lower bounds are self-contained—together with Corollaries 1.3–1.5 and Proposition 8.1, which are proved from first principles.
- **Mechanization boundary:** Comparator (`comparator.json`) independently compares only `OneDensityUniversality.main_target` against `Challenge.lean`, establishing Theorem 1.2(a) (Conjecture 5.1 of Campos–Morris–Morris–Riordan, arXiv:2612.11595) conditional solely on the explicit hypothesis `CMMRCoverWeightLowerBound` packaging Lemmas 2.9 and 2.10 of arXiv:2612.11595, with only the three standard Lean axioms. Theorem 1.1 (`OneDensityUniversality.polylog_cover_probability_ineq` and `OneDensityUniversality.polylog_cover_probability_ineq_exp` in `MainCover.lean`) is an unconditional Lean-proved ingredient used inside the proof of `OneDensityUniversality.main_target` (checked by Lean's kernel via `lake build` and `leanchecker`, not separately targeted by `comparator.json`). Outside the Lean archive, `RESEARCH_NOTE.pdf` proves the sharp spanning specializations of Theorem 1.2(b)—whose universality upper bounds apply Theorem 1.2(a) and therefore inherit the pre-embedding and fragment-cover lemmas (Lemmas 2.9–2.10 of arXiv:2612.11595), while its extremal 1-density calculations (including the K_r-free 1-density characterization and strict separation from the Turán ceiling for every r ≥ 4 and every even q ≥ 4 at Δ = (r - 2)(q + 1) - 1, with unique minimal counterexample (4, 9)) and first-moment lower bounds are proved directly from first principles—as well as Corollaries 1.3–1.5 (hypergraph universality, lower tails, spread large deviations, and Question 7.1) and Proposition 8.1 (linear-in-K_* containers), which are proved completely from first principles without external preprints.
- **Statement divergences from source paper:** OneDensityUniversality.main_target states the edge-density lower bound as min(1, n^(-1/λ + ε)) ≤ p(n) so that p(n) remains in [0, 1] when ε ≥ 1/λ, and takes CMMRCoverWeightLowerBound (Lemmas 2.9–2.10 of arXiv:2612.11595) as an explicit hypothesis rather than an axiom. Theorem 1.1 (polylog_cover_probability_ineq) has zero external hypotheses and matches the paper statement verbatim.

## 3. Proof architecture and module map

Theorem 1.1 tracks a single hard-core potential Ψ̃_t(H) = α_t B(H, ρ_t) + λ_D D̃(H, ρ_t) directly without container fingerprinting. Hard-core calculus (Lemma 2.1) identifies ∂_u M(H, 1 - e^(-u)) = B(H, 1 - e^(-u)) and proves D̃ ≥ 0 via the KL chain rule, allowing a 1D Mean Value Theorem extraction of ρ₀ ∈ (0, 2/3) with B(F, ρ₀) ≤ (10/9) M(F, p) / (-ln(1 - p)). A pathwise bijection (Lemma 2.2) closes both the linear-r regime p ≥ 30rq and the small-edge base of the rank induction, while a uniform-sprinkle Park–Pham bound (Lemma 2.3) closes M(F, ρ₀) ≤ 1/50. In the main regime, backward induction (Proposition 4.1) runs s < (ln N) ln(er) gradual rank-shrinking rounds of ⌈ln N⌉ sub-steps each, combining γ-thinning (Lemma 2.4), global (Z_I, T_diff) switching for c-routable edges and non-minimal c-cliffs (Lemmas 3.1–3.2), and a 2-rule outer decision tree with unit-gain drift and survival contraction (Theorem 3.3). Section 5.1 combines Theorem 1.1 with Lemmas 2.9–2.10 of arXiv:2612.11595 to prove Theorem 1.2(a); Sections 5.2–5.3 combine Theorem 1.2(a) (which inherits Lemmas 2.9–2.10 of arXiv:2612.11595 for its universality upper bounds) with self-contained extremal 1-density calculations and first-moment lower bounds to prove Theorem 1.2(b); and Sections 6–8 prove Corollaries 1.3–1.5 and Proposition 8.1 completely from first principles without external preprints.

Total Lean source: **13 modules** (**11,406 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BackwardInd.lean`](BackwardInd.lean) | 2052 | BackwardInd: Multi-Sub-Step Backward Induction (Proposition 4.1) — `backward_induction_at_zero` (L1806) |
| [`Challenge.lean`](Challenge.lean) | 142 | Spanning 1-Density Universality in Random Graphs — `CompleteEdge` (L47), `MaxDegreeLE` (L52), `HasOneDensityLE` (L57), `UniversalFor` (L63), `InCMMRFamily` (L71), `fragmentHypergraph` (L79), +4 more |
| [`CliffSwitching.lean`](CliffSwitching.lean) | 936 | CliffSwitching: Non-Minimal Cliff Switching and Uniform Large-Subset $c$-Badness — `gRemStar` (L29), `kAStar` (L34), `fTop` (L39), `fTopRout` (L44), `cCliffTop` (L52), `fSurvStar` (L64), +3 more |
| [`Defs.lean`](Defs.lean) | 105 | Shared Definitions for Spanning 1-Density Universality in Random Graphs — `CompleteEdge` (L28), `MaxDegreeLE` (L33), `HasOneDensityLE` (L38), `UniversalFor` (L44), `InCMMRFamily` (L52), `fragmentHypergraph` (L60), +3 more |
| [`HardCore.lean`](HardCore.lean) | 919 | HardCore: Hard-Core Calculus, Russo Identity, KL Upper Bound, and Bernoulli Helpers — `blockProb_eq_one_sub_marg_div` (L41), `hcMarg_singleton_le` (L122), `expectedBlocked_eq_card_sub_expected_card_div` (L133), `hasDerivAt_negLogIndep` (L200), `hasDerivAt_negLogIndep_u` (L239), `negLogIndep_le_neg_log_one_sub_mul_expectedBlocked` (L332), +7 more |
| [`HypergraphBase.lean`](HypergraphBase.lean) | 652 | HypergraphBase: Shared Hypergraph, Hard-Core, Cover-Weight, and Thinning Definitions — `IsHypergraphOn` (L41), `IsAntichainOn` (L45), `minFamily` (L49), `indepSets` (L53), `activeVerts` (L57), `activity` (L61), +74 more |
| [`MainCover.lean`](MainCover.lean) | 584 | MainCover: $\delta$-Free Polylogarithmic and Linear-$r$ Hypergraph Cover-Probability Inequality — `polylog_cover_probability_ineq` (L367), `polylog_cover_probability_ineq_exp` (L560) |
| [`OuterTree.lean`](OuterTree.lean) | 1279 | OuterTree: Simplified 2-Rule Outer-Tree Drift ($K_0 = 1$) and 4-Line Survival Contraction — `OuterTreeResult` (L31), `exists_outer_tree` (L1012), `outerTree_survival_contraction` (L1096), `outerTree_perEdge_survival_decay` (L1152) |
| [`ParkPham.lean`](ParkPham.lean) | 1456 | ParkPham: Elementary Uniform-Sprinkle Small-Probability Park–Pham Bound — `parkPham_smallProb_bound` (L1190) |
| [`SmallEdge.lean`](SmallEdge.lean) | 616 | SmallEdge: Small-Edge Single-Density and $u$-MVT Inequality — `smallEdge_pointwise_bound` (L394), `smallEdge_uMVT_bound` (L437), `smallEdge_spec1` (L536), `smallEdge_spec2` (L572) |
| [`Solution.lean`](Solution.lean) | 39 | Solution: Spanning $1$-Density Universality in Random Graphs — `main_target` (L27) |
| [`Thinning.lean`](Thinning.lean) | 1454 | Thinning: $\gamma$-Thinning Coupling and Universal Thinning-KL Drift — `thinNextDensity_pos` (L27), `thinNextDensity_lt_one` (L32), `thinNextDensity_ge_mul` (L38), `thinRemVerts_subset` (L47), `thinRemHyp_isAntichainOn` (L52), `thinLaw_nonneg` (L102), +6 more |
| [`Universality.lean`](Universality.lean) | 1172 | Universality: Deduction of Spanning $1$-Density Universality (Conjecture 5.1) — `main_target_proof` (L956) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=13 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms OneDensityUniversality.main_target'
```
