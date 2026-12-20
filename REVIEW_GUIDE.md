# Review guide: A δ-Free Component-Localized Cover-Probability Inequality and 1-Density Universality in Random Graphs and Hypergraphs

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
| `OneDensityUniversality.parkPham_sprinkle_bound_part1` | Lemma 2.3(1) (single-log Park–Pham sprinkle bound, arbitrary M_{ρ₀}) |
| `OneDensityUniversality.parkPham_sprinkle_bound_part2` | Lemma 2.3(2) (single-log Park–Pham sprinkle bound, M_{ρ₀} ≤ δ_M) |
| `OneDensityUniversality.smallEdge_halved_bound` | Lemma 2.2(2)(i) (small-edge u-MVT inequality and integer-optimal 5 r₀) |
| `OneDensityUniversality.smallEdge_pade_q71_bound` | Lemma 2.2(2)(ii) ([0/1]-Padé constant-1 Question 7.1 inequality) |
| `OneDensityUniversality.hcMarg_harris_half_lower_bound` | Lemma 2.1(4) (Harris hard-core marginal lower bound for ρ < 1/(2Δ₀)) |

- **Formalized scope:** Comparator independently verified OneDensityUniversality.main_target (Theorem 1.2(a) / Conjecture 5.1 of arXiv:2612.11595, in Solution.lean / Universality.lean) against Challenge.lean under the explicit Prop hypothesis CMMRCoverWeightLowerBound packaging Lemmas 2.9–2.10 of arXiv:2612.11595, using only the three standard Lean axioms (propext, Quot.sound, Classical.choice). Within the same verified Lean archive (checked by lake build and leanchecker, not separately listed in comparator.json), all of Sections 2–4—including the full four-regime component-localized Theorem 1.1(a) (OneDensityUniversality.cover_probability_ineq_a, cover_probability_ineq_a_exp, cover_probability_ineq_global_exp in MainCover.lean), the (1 - ε) sharp-prefactor inequality of Theorem 1.1(b) (OneDensityUniversality.cover_probability_ineq_b in MainCover.lean), and the general [0/1]-Padé inequality (2.5) of Lemma 2.2(2)(ii) (OneDensityUniversality.smallEdge_pade_q71_bound in SmallEdge.lean), built unconditionally across HypergraphBase, HardCore, Components, SmallEdge, ParkPham, Thinning, CliffSwitching, OuterTree, HarrisThinning, BackwardCore, BackwardGlobal, BackwardLocal, and MainCover—are proved with zero custom axioms. Outside the Lean archive, RESEARCH_NOTE.pdf proves the c_* = 1 sharpness examples of Theorem 1.1(b) (§4.4), both the r₀ ∈ {2, 3} exact-antiderivative refinements (1.753, 2.362) and the K_sub(r₀) specialization (M_ρ(G) ≥ τ_{ρ/K_sub(r₀)}(G) for r₀ ≥ 2) of Lemma 2.2(2)(ii), Theorem 1.2(b) (whose spanning universality upper bounds inherit Lemmas 2.9–2.10 of arXiv:2612.11595 through Theorem 1.2(a), while the complete exact K_r-free 1-density classification across all r ≥ 3, Δ ≥ 2 and first-moment lower bounds are self-contained), Corollaries 1.3–1.5, and Proposition 8.1 from first principles without external preprints.
- **Mechanization boundary:** Comparator (comparator.json) independently compares OneDensityUniversality.main_target against Challenge.lean, verifying Theorem 1.2(a) (Conjecture 5.1 of Campos–Morris–Morris–Riordan, arXiv:2612.11595) conditional solely on the explicit hypothesis CMMRCoverWeightLowerBound packaging Lemmas 2.9–2.10 of arXiv:2612.11595, using only the three standard Lean axioms. Within the same Lean archive (verified by lake build and leanchecker, not separately targeted by comparator.json), all of Sections 2–4—including the full four-regime component-localized Theorem 1.1(a) (OneDensityUniversality.cover_probability_ineq_a in MainCover.lean), the (1 - ε) sharp-prefactor inequality of Theorem 1.1(b) (OneDensityUniversality.cover_probability_ineq_b in MainCover.lean), and the general [0/1]-Padé inequality (2.5) of Lemma 2.2(2)(ii) (OneDensityUniversality.smallEdge_pade_q71_bound in SmallEdge.lean)—are proved unconditionally with zero custom axioms. Outside the Lean archive, RESEARCH_NOTE.pdf proves the c_* = 1 sharpness examples (singletons and complete a-partite hypergraphs K_{b,...,b}^(a) in Theorem 1.1(b) / §4.4), both the r₀ ∈ {2, 3} exact-antiderivative refinements (1.753, 2.362) and the concluding K_sub(r₀) specialization (M_ρ(G) ≥ τ_{ρ/K_sub(r₀)}(G) for r₀ ≥ 2) of Lemma 2.2(2)(ii), Theorem 1.2(b) (whose universality upper bounds apply Theorem 1.2(a) and therefore inherit Lemmas 2.9–2.10 of arXiv:2612.11595, while its complete exact K_r-free 1-density classification across all r ≥ 3, Δ ≥ 2 and first-moment lower bounds are self-contained), Corollaries 1.3–1.5 (simultaneous optimal-palette rainbow and uncoloured hypergraph universality at (ln n)², log-free fixed-H and Poisson-rate universal lower tails, spread large deviations, and sublinear o(r) / single-log Question 7.1 bounds), and Proposition 8.1 (component-localized linear-in-K_*(H₀) containers), all proved completely from first principles without external preprints.
- **Statement divergences from source paper:** OneDensityUniversality.main_target states the edge-density lower bound as min(1, n^(-1/λ + ε)) ≤ p(n) so that p(n) remains in [0, 1] when ε ≥ 1/λ, and takes CMMRCoverWeightLowerBound (Lemmas 2.9–2.10 of arXiv:2612.11595) as an explicit hypothesis rather than an axiom. OneDensityUniversality.cover_probability_ineq_a, cover_probability_ineq_a_exp, and cover_probability_ineq_b (in MainCover.lean) have zero external hypotheses and match the inequalities of Theorem 1.1(a)–(b) verbatim, and SmallEdge.lean formalizes the general [0/1]-Padé inequality (2.5) of Lemma 2.2(2)(ii) as OneDensityUniversality.smallEdge_pade_q71_bound (and r₀ = 1 as smallEdge_rank_one). The final optimality/sharpness examples of Theorem 1.1(b) (singletons and complete a-partite hypergraphs K_{b,...,b}^(a) attaining c_* = 1) as well as both the r₀ ∈ {2, 3} exact-antiderivative refinements (1.753, 2.362) and the concluding K_sub(r₀) specialization (M_ρ(G) ≥ τ_{ρ/K_sub(r₀)}(G) for r₀ ≥ 2) of Lemma 2.2(2)(ii) are proved in prose in RESEARCH_NOTE.pdf and not formalized in Lean.

## 3. Proof architecture and module map

Passing to F₀ = Min(F) and decomposing into 2-section connected components splits M_p and τ_q additively, reducing Theorem 1.1 to a single connected antichain. Hard-core calculus (Lemma 2.1) identifies ∂_u M_{1 - e^(-u)}(H) = B_{1 - e^(-u)}(H), proves D(H, ρ) = (-ln(1 - ρ)) B_ρ(H) - M_ρ(H) ≥ 0 via the KL chain rule, and establishes Harris's marginal lower bound p_J > (ρ/2)^|J| for ρ < 1/(2Δ₀). A minimal-residual bijection with sharpened antiderivatives (Lemma 2.2) closes both the integer-optimal linear 5 r₀ branch and the (1 + o(1)) r₀/ln(e r₀) Padé Question 7.1 bound, while a single-log Park–Pham sprinkle bound valid for all L ≥ (150/η_m) ln(e r) (Lemma 2.3) handles small M_{ρ₀} and small-M_p components. Working with unnormalized D eliminates γ-thinning drift identically (Lemma 2.4), while shrinking maps preserve Δ₀, N_cc, M_cc. Local-degree unified cliff switching (Lemma 3.1) bounds fibers by min(C(|V|, ≤ j), Δ₀ C(k_i - 1, ≤ j)) so surviving top edges have uniformly c-bad large proper subsets (Lemma 3.2). Below 1/(2Δ₀), Harris correlation forces every top edge into C_cliff(A), closing the single-log bounded-degree regime directly without an outer tree (Proposition 4.1). Above 1/(2Δ₀) or in the global regime, a filtration-free one-pass finite-tree recursion (Proposition 4.3) combines a linear fugacity schedule, the 2-rule outer tree (Theorem 3.3), and an Abel-summation stall lemma (Lemma 4.2) with plain 1D Lagrange MVT on t^(-1) h(t²) to prove Theorem 1.1(a)–(b). Section 5 proves Theorem 1.2 (isolating arXiv:2612.11595 Lemmas 2.9–2.10 in §5.1 and proving the complete exact K_r-free classification in §5.3); Sections 6–8 prove Corollaries 1.3–1.5 and Proposition 8.1 completely from first principles.

Total Lean source: **17 modules** (**20,152 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BackwardCore.lean`](BackwardCore.lean) | 3072 | BackwardCore: Abel Stall Lemma and Unified Filtration-Free Finite-Tree 1-Pass Kernel — `abel_stall_lemma` (L77), `linFugacity` (L281), `linDensity` (L285), `linGamma` (L289), `linDensity_zero` (L318), `linDensity_pos` (L327), +26 more |
| [`BackwardGlobal.lean`](BackwardGlobal.lean) | 1243 | BackwardGlobal: Proposition 4.3(a) (Global Vertex-Count 1-Pass Backward Bound) — `backward_global_bound` (L1123) |
| [`BackwardLocal.lean`](BackwardLocal.lean) | 1441 | BackwardLocal: Proposition 4.3(b) (Local-Degree / Edge-Count 1-Pass Backward Bound) — `backward_local_bound` (L1197) |
| [`Challenge.lean`](Challenge.lean) | 142 | Spanning 1-Density Universality in Random Graphs — `CompleteEdge` (L47), `MaxDegreeLE` (L52), `HasOneDensityLE` (L57), `UniversalFor` (L63), `InCMMRFamily` (L71), `fragmentHypergraph` (L79), +4 more |
| [`CliffSwitching.lean`](CliffSwitching.lean) | 804 | CliffSwitching: Local-Degree Unified Cliff Switching and Uniform Large-Subset $c$-Badness — `gRemStar` (L30), `kAStar` (L35), `fTop` (L40), `cCliff` (L46), `fSurvStar` (L59), `unified_cliff_switching_bound` (L683), +2 more |
| [`Components.lean`](Components.lean) | 524 | Components: 2-Section Connected Components, Additivity, and Unified Threshold Multipliers — `twoSectionEdgeRel` (L33), `edgeComp` (L37), `components` (L42), `maxCompVerts` (L48), `maxCompEdges` (L53), `localDegScale` (L60), +20 more |
| [`Defs.lean`](Defs.lean) | 105 | Shared Definitions for Spanning 1-Density Universality in Random Graphs — `CompleteEdge` (L28), `MaxDegreeLE` (L33), `HasOneDensityLE` (L38), `UniversalFor` (L44), `InCMMRFamily` (L52), `fragmentHypergraph` (L60), +3 more |
| [`HardCore.lean`](HardCore.lean) | 1314 | HardCore: Hard-Core Calculus, Russo Identity, KL Upper Bound, and Bernoulli Helpers — `blockProb_eq_one_sub_marg_div` (L41), `hcMarg_singleton_le` (L122), `expectedBlocked_eq_card_sub_expected_card_div` (L133), `hasDerivAt_negLogIndep` (L200), `hasDerivAt_negLogIndep_u` (L239), `negLogIndep_le_neg_log_one_sub_mul_expectedBlocked` (L332), +11 more |
| [`HarrisThinning.lean`](HarrisThinning.lean) | 977 | HarrisThinning: Filtration-Free Single-Window Harris-Thinning Single-Log Bound — `harris_thinning_bound` (L721) |
| [`HypergraphBase.lean`](HypergraphBase.lean) | 726 | HypergraphBase: Shared Hypergraph, Hard-Core, Cover-Weight, and Thinning Definitions — `IsHypergraphOn` (L41), `IsAntichainOn` (L45), `minFamily` (L49), `indepSets` (L53), `activeVerts` (L57), `activity` (L61), +88 more |
| [`MainCover.lean`](MainCover.lean) | 2284 | MainCover: Theorem 1.1(a)–(b) ($\delta$-Free Component-Localized, Local-Degree, and Linear-$r_0$ Hypergraph Cover-Probability Inequality & Exact Prefactor $c_*  — `exists_harris_uMVT_density` (L314), `exists_sqrt_uMVT_density` (L404), `cover_probability_ineq_a` (L1067), `cover_probability_ineq_a_exp` (L1183), `cover_probability_ineq_global_exp` (L1213), `cover_probability_ineq_b` (L2161) |
| [`OuterTree.lean`](OuterTree.lean) | 1297 | OuterTree: Simplified 2-Rule Outer-Tree Drift ($K_0 = 1$) and 4-Line Survival Contraction — `OuterTreeResult` (L31), `exists_outer_tree` (L1004), `outerTree_drift_unnorm` (L1091), `outerTree_survival_contraction` (L1115), `outerTree_perEdge_survival_decay` (L1171) |
| [`ParkPham.lean`](ParkPham.lean) | 1993 | ParkPham: Unified 1-Formula Floor-Free Single-Log Sprinkle Bound — `parkPham_sprinkle_bound_part1` (L1746), `parkPham_sprinkle_bound_part2` (L1835) |
| [`SmallEdge.lean`](SmallEdge.lean) | 1434 | SmallEdge: Small-Edge Single-Density, Halved Multiplier, and Padé Q7.1 Inequalities — `smallEdge_pointwise_bound` (L397), `smallEdge_rank_one` (L954), `smallEdge_halved_bound` (L1000), `smallEdgeMult_gt_one` (L1125), `smallEdgeMult_anti` (L1136), `smallEdge_mult_bound` (L1148), +6 more |
| [`Solution.lean`](Solution.lean) | 41 | Solution: Spanning $1$-Density Universality in Random Graphs — `main_target` (L29) |
| [`Thinning.lean`](Thinning.lean) | 1583 | Thinning: $\gamma$-Thinning Coupling and Universal Thinning-KL Drift — `thinNextDensity_pos` (L27), `thinNextDensity_lt_one` (L32), `thinNextDensity_ge_mul` (L38), `thinRemVerts_subset` (L47), `thinRemHyp_isAntichainOn` (L52), `thinLaw_nonneg` (L102), +11 more |
| [`Universality.lean`](Universality.lean) | 1172 | Universality: Deduction of Spanning $1$-Density Universality (Conjecture 5.1) — `main_target_proof` (L956) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=17 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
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
