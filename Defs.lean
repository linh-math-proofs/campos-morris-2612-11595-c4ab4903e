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
# Shared Definitions for Spanning 1-Density Universality in Random Graphs

Verbatim mirror of the custom definitions from `Challenge.lean` (zero `sorry`s) so `Solution.lean`
and helper modules can `public import Defs` while `Challenge.lean` remains standalone for Palomar.
Matches Conjecture 5.1 (`\label{conj:1dens}`) and Lemmas 2.9–2.10 of
Campos–Morris–Morris–Riordan, *Universality in random graphs via containers*, arXiv:2612.11595.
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

end OneDensityUniversality
