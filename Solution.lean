module

public import Defs
public import Universality

/-!
# Solution: Spanning $1$-Density Universality in Random Graphs

Top-level assembly proving `OneDensityUniversality.main_target` (Conjecture 5.1 of
Campos–Morris–Morris–Riordan, arXiv:2612.11595) from the self-contained component-localized,
local-degree, and linear-$r_0$ hypergraph cover-probability inequality
(`MainCover.cover_probability_ineq_a`, `MainCover.cover_probability_ineq_b`, built on
`HypergraphBase`, `HardCore`, `Components`, `SmallEdge`, `ParkPham`, `Thinning`,
`CliffSwitching`, `OuterTree`, `HarrisThinning`, `BackwardCore`, `BackwardGlobal`,
and `BackwardLocal`) together with the explicit hypothesis `CMMRCoverWeightLowerBound`
(`Universality.main_target_proof`).
-/

@[expose] public section

namespace OneDensityUniversality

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
      Filter.atTop (nhds 1) :=
  main_target_proof hCMMR Δ hΔ lam hlam ε hε p hp

end OneDensityUniversality
