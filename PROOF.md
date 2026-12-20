# A δ-Free Component-Localized Cover-Probability Inequality and 1-Density Universality in Random Graphs and Hypergraphs

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e>
- **Source problem:** arXiv:2612.11595
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25362255>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We prove a self-contained, $\delta$-free hypergraph cover-probability inequality localized to the $2$-section connected components of $\mathcal{F}_0 := \operatorname{Min}(\mathcal{F})$. Whenever $p \ge K_*(\mathcal{F}_0)\,q$ (across four regimes: $5 r_0$, $6{,}500(\ln N_{\mathrm{cc}})\ln(e r_0)$, $1{,}800\Delta_0\ln(e r_0\Delta_0)$, and $20{,}000 X_{\mathrm{cc}}$) or $\min(p, \frac{1}{2\Delta_0}) \ge 900\ln(e r_0\Delta_0)\,q$, the $p$-random subset $V_p \subseteq V_0$ avoids $\mathcal{F}$ with probability at most $(1 - p)^{\frac{2}{3q}\tau_q(\mathcal{F})}$, with sharp asymptotic prefactor $1 - \varepsilon$. A filtration-free finite-tree recursion tracks zero-drift hard-core slack via $\gamma$-thinning, cliff switching, and Harris thinning. Combined with lemmas of Campos, Morris, Morris, and Riordan, this resolves their spanning $1$-density universality conjecture in $G(n, p)$ and classifies exact $K_r$-free $1$-densities. Independently, it yields rainbow hypergraph universality at $(\ln n)^2$, log-free and Poisson-rate lower tails, spread large deviations, $o(r)$ and single-log Question~7.1 bounds, and linear component-localized containers.

\setcounter{tocdepth}{1}

## Introduction and Main Results

A graph $G$ is *universal* for a family $\cH$ if $G$ contains a copy of every $H \in \cH$. Determining the threshold in the binomial random graph $G(n, p)$ for universality with respect to $n$-vertex graphs of maximum degree at most $\Delta$ has driven random-graph embedding theory for twenty-five years. Alon, Capalbo, Kohayakawa, R\"odl, Ruci\'nski, and Szemer\'edi~\cite{ACKRRS00} established almost-spanning universality for $p \gg (\log n / n)^{1/\Delta}$, Dellamonica, Kohayakawa, R\"odl, and Ruci\'nski~\cite{DKRR15} extended the same exponent to spanning graphs, and Conlon, Ferber, Nenadov, and \v{S}kori\'c~\cite{CFNS17} together with Ferber and Nenadov~\cite{FN18} reached $p \ge n^{-1/(\Delta-1)+o(1)}$ for almost-spanning graphs and $p \ge n^{-1/(\Delta-1/2)+o(1)}$ for spanning graphs. Outside the absorption milestones of Montgomery~\cite{Mon19} for spanning trees and Ferber, Kronenberg, and Luh~\cite{FKL19} for $\Delta = 2$, the $1/(\Delta - 1)$ exponent remained a stubborn barrier until Campos, Morris, Morris, and Riordan~\cite{CMMR26} introduced a container-based framework built on the Park--Pham threshold theorem~\cite{PP24} (confirming the Kahn--Kalai conjecture~\cite{KK07}; see also Frankston, Kahn, Narayanan, and Park~\cite{FKNP21}), the Lu--Sz\'ekely local lemma~\cite{LSz07}, and the hypergraph container machinery of Campos and Samotij~\cite{CS26} and Campos and Cheng~\cite{CC26}.

Campos, Morris, Morris, and Riordan~\cite[Theorem~1.3]{CMMR26} proved spanning universality in $G(n, p)$ down to the $2$-density threshold $p \ge n^{-1/m_2(H)+\varepsilon}$, yielding $p \ge n^{-2/(\Delta+2)+\varepsilon}$ for all bounded-degree graphs and $p \ge n^{-2/(\Delta+1)+\varepsilon}$ for bipartite bounded-degree graphs. They conjectured~\cite[Conjecture~5.1]{CMMR26} that the $2$-density $m_2(H)$ can be replaced by the $1$-density $m_1(H)$, which matches the $K_{\Delta+1}$-factor threshold of Johansson, Kahn, and Vu~\cite{JKV08} up to $n^{o(1)}$ and pins down the optimal universality exponent for every family closed under disjoint unions. As they showed in~\cite[Theorem~5.3]{CMMR26}, the sole obstruction to passing from $m_2(H)$ to $m_1(H)$ was the dependence on $\delta$ in the cover-probability inequality of Campos and Cheng~\cite[Theorem~1.2]{CC26}, which requires $0 < q < \delta < 1/2$ and $p \ge 2^{12}\delta^{-1}\log(1/\delta)(\log N)(\log r)\,q$ (restated with $(\log N)^2$ in~\cite[Theorem~2.1]{CMMR26}): at the $1$-density scale ($m = n$), the required $\delta' \approx \omega / (p n)$ shrinks polynomially in $n$ and even drops below $q$ whenever $\lambda > 2$.

### Main cover-probability inequality

Let $V_0$ be a finite set. For any hypergraph $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$, write
\[
  \Min(\cF) := \{E \in \cF : \text{no } E' \in \cF \text{ satisfies } E' \subsetneq E\}
\]
for its antichain of inclusion-minimal edges, $\Delta(\cF) := \max_{v \in V_0} |\{E \in \cF : v \in E\}|$ (with $\Delta(\emptyset) := 0$ and $\max \emptyset := 0$), $\rank(\cF) := \max\{|E| : E \in \cF\}$ (with $\rank(\emptyset) := 0$), and
\[
  \cI(\cF) := \{W \subseteq V_0 : E \nsubseteq W \text{ for all } E \in \cF\}
\]
for its family of independent sets. We call $\cF$ *$r$-bounded* if $\rank(\cF) \le r$. For $p \in [0, 1]$, let $V_p \subseteq V_0$ be the $p$-random subset retaining each element independently with probability $p$, and for $p \in (0, 1)$ define
\[
  M_p(\cF) := -\ln \Prb\bigl(V_p \in \cI(\cF)\bigr) \in [0, \infty),
\]
which is finite because $\emptyset \in \cI(\cF)$ has probability $(1-p)^{|V_0|} > 0$. A family $\cC \subseteq 2^{V_0} \setminus \{\emptyset\}$ *covers* $\cF$ if every $E \in \cF$ contains some $S \in \cC$. For $q > 0$, we define its *$q$-weight* $w_q(\cC) := \sum_{S \in \cC} q^{|S|}$ and the *minimum integral cover weight*
\[
  \tau_q(\cF) := \min\bigl\{w_q(\cC) : \cC \subseteq 2^{V_0} \setminus \{\emptyset\} \text{ covers } \cF\bigr\},
\]
with $\tau_q(\emptyset) := 0$.

**Theorem ($\delta$-free component-localized cover-probability inequality and sharp prefactor $c_* = 1$).** 
Let $V_0$ be a finite set, let $r \ge 1$ be an integer, and let $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$ be an $r$-bounded hypergraph on $V_0$. Pass to the minimal antichain $\cF_0 := \Min(\cF)$ and decompose $\cF_0 = \bigsqcup_{\alpha \in \cA} \cF_{0, \alpha}$ into its connected components in its $2$-section (the equivalence classes of edges generated by $E \cap E' \neq \emptyset$, with pairwise disjoint active vertex sets $V_\alpha := \bigcup_{E \in \cF_{0, \alpha}} E$). Define the active vertex set $\Vact(\cF_0) := \bigsqcup_{\alpha \in \cA} V_\alpha \subseteq \Vact(\cF) := \bigcup_{E \in \cF} E \subseteq V_0$, maximum component vertex count
\[
  N_{\mathrm{cc}} := \max\bigl(\{2\} \cup \{|V_\alpha| : \alpha \in \cA\}\bigr) \le N_0 := \max\bigl(2, |\Vact(\cF_0)|\bigr) \le N := \max\bigl(2, |\Vact(\cF)|\bigr),
\]
effective rank $r_0 := \max\bigl(\{1\} \cup \{|E| : E \in \cF_0\}\bigr) \le \min(r, N_{\mathrm{cc}}) \le \min(r, N)$, maximum vertex degree $\Delta_0 := \max\bigl(1, \Delta(\cF_0)\bigr)$, maximum component minimal-edge count $M_{\mathrm{cc}} := \max\bigl(\{2\} \cup \{|\cF_{0, \alpha}| : \alpha \in \cA\}\bigr) \le M_0 := \max(2, |\cF_0|) \le \max(2, N_0 \Delta_0)$, and component-localized local-degree scale
\begin{equation}
  X_{\mathrm{cc}} \;:=\; \max\!\Bigl(\ln(e\,r_0),\;\; \ln(e\,\Delta_0),\;\; \min\!\bigl(\sqrt{\ln M_{\mathrm{cc}}},\;\; \sqrt{r_0\,\ln(2\Delta_0)}\bigr)\Bigr).
\end{equation}

- \textup{(Explicit $\frac{2}{3}$-prefactor bound, $C_0 := 6{,}500$.)} Define the unified threshold multiplier
\begin{equation}
  K_*(\cF_0) \;:=\; \min\!\Bigl(5\,r_0,\;\; 6{,}500\,(\ln N_{\mathrm{cc}})\,\ln(e\,r_0),\;\; 1{,}800\,\Delta_0\,\ln(e\,r_0\,\Delta_0),\;\; 20{,}000\,X_{\mathrm{cc}}\Bigr).
\end{equation}
For every $q > 0$ and every $p \in (0, 1)$ satisfying either $p \ge K_*(\cF_0)\,q$ (in particular, whenever $p \ge 6{,}500\,(\ln N)\,\ln(e r)\,q$) or $\min\bigl(p, \frac{1}{2\Delta_0}\bigr) \ge 900\,\ln(e\,r_0\,\Delta_0)\,q$, we have
\begin{equation}
  M_p(\cF) \;\ge\; \frac{2\bigl(-\ln(1 - p)\bigr)}{3\,q}\,\tau_q(\cF) \;\ge\; \frac{2\,p}{3\,q}\,\tau_q(\cF),
\end{equation}
or equivalently $\Prb\bigl(V_p \in \cI(\cF)\bigr) \le (1 - p)^{\frac{2}{3q}\tau_q(\cF)} \le \exp\bigl(-\frac{2p}{3q}\tau_q(\cF)\bigr)$.

- \textup{(Exact asymptotic prefactor $c_* = 1$ with polynomial $C(\varepsilon)$.)} For every $\varepsilon \in (0, 1/3]$, every $q > 0$, and every $p \in (0, 1)$ satisfying either
\begin{equation}
\begin{aligned}
  p \;\ge\; \min\Bigl(&\lceil 2\,\varepsilon^{-1}\ln(e/\varepsilon)\rceil\,r_0,\;\; 3{,}000\,\varepsilon^{-4}\,(\ln N_{\mathrm{cc}})\,\ln(e\,r_0), \\
  &400\,\varepsilon^{-2}\ln(e/\varepsilon)\,\Delta_0\,\ln(e\,r_0\,\Delta_0),\;\; 6{,}000\,\varepsilon^{-4}\,X_{\mathrm{cc}}\Bigr)\,q
\end{aligned}
\end{equation}
or $\min\bigl(p, \frac{1}{2\Delta_0}\bigr) \ge 200\,\varepsilon^{-2}\ln(e/\varepsilon)\,\ln(e\,r_0\,\Delta_0)\,q$, we have
\begin{equation}
  M_p(\cF) \;\ge\; (1 - \varepsilon)\,\frac{-\ln(1 - p)}{q}\,\tau_q(\cF) \;\ge\; (1 - \varepsilon)\,\frac{p}{q}\,\tau_q(\cF).
\end{equation}
The asymptotic prefactor $c_* = 1$ is best possible: singletons $\cF = \{\{v_1\}\}$ satisfy $M_p(\cF) = \frac{-\ln(1 - p)}{q}\tau_q(\cF)$ identically for all $p, q$, and the complete $a$-partite $a$-uniform hypergraph $K_{b, \dots, b}^{(a)}$ ($a \ge 2$ parts of size $b \ge 1$) satisfies $M_p(K_{b, \dots, b}^{(a)}) / \bigl(\frac{-\ln(1 - p)}{q}\tau_q(K_{b, \dots, b}^{(a)})\bigr) \to 1^-$ as $p / (q\ln a) \to \infty$ at $q = 1/b$.

Theorem~(thm:main-cover) removes both the $\delta^{-1}\log(1/\delta)$ blowup and the $0 < q < \delta < 1/2$ floor of Campos and Cheng~\cite[Theorem~1.2]{CC26}. In particular, for any $q > 0$, $\delta > 0$, and $p \in (0, 1)$ with $p \ge K_*(\cF_0)\,q$, if $\tau_q(\cF) \ge \frac{3}{2}\delta q |V_0|$ (and a fortiori under the hypothesis $\tau_q(\cF) \ge 4\delta q |V_0|$ of Campos and Cheng~\cite[Conjecture~1.3]{CC26} and Campos, Morris, Morris, and Riordan~\cite[Conjecture~5.2]{CMMR26}, without needing $q < \delta < 1/2$), then~(eq:main-cover-bound) yields $\Prb(V_p \in \cI(\cF)) \le (1 - p)^{\delta|V_0|} \le e^{-\delta p |V_0|}$. For bounded-degree hypergraphs ($\Delta_0 = O(1)$), the multiplier $K_*(\cF_0) = O_{\Delta_0}(\ln(e r_0))$ eliminates all vertex-count dependence and confirms the bounded-degree case of Conjecture~1.3 of Campos and Cheng~\cite{CC26} (with a $\Delta_0$-dependent constant and without requiring $q < \delta < 1/2$), while the $X_{\mathrm{cc}}$ branch extends the single-log $O(\ln(e r_0))$ regime to all polynomial-degree hypergraphs with $M_{\mathrm{cc}} \le \exp\bigl(O((\ln(e r_0))^2)\bigr)$.

### Spanning \texorpdfstring{$1$
{1}-density universality and complete \texorpdfstring{$K_r$}{Kr}-free classification}

For any $k$-uniform hypergraph (or *$k$-graph*) $H$ with $k \ge 2$ (simple graphs corresponding to $k = 2$), define its *$1$-density* and *$k$-density* (with $\max\emptyset := 0$) by
\begin{equation}
\begin{aligned}
  m_1(H) &:= \max\left\{\frac{e(F)}{v(F) - 1} : F \subseteq H,\; v(F) \ge 2\right\}, \\
  m_{(k)}(H) &:= \max\left\{\frac{e(F) - 1}{v(F) - k} : F \subseteq H,\; e(F) \ge 2\right\},
\end{aligned}
\end{equation}
so that $m_{(2)}(H) = m_2(H)$ for every simple graph $H$ with $e(H) \ge 2$. Write $t_s(v) := e(T(v, s))$ for the number of edges in the $s$-partite Tur\'an graph on $v$ vertices. Combining Theorem~(thm:main-cover)(a) with Lemmas~2.9 and~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} resolves their Conjecture~5.1 unconditionally, and pairing Theorem~(thm:spanning)(a) with self-contained extremal $1$-density calculations and first-moment lower bounds yields sharp spanning thresholds for bounded-degree, bipartite, and $K_r$-free graphs---including a complete exact closed-form classification of $\lamKr(r, \Delta)$ for every $r \ge 3$ and $\Delta \ge 2$.

**Theorem (Spanning $1$-density universality and exact bounded-degree, bipartite, and $K_r$-free thresholds).** \hfill

- \textup{(Spanning $1$-density universality, \cite[Conjecture~5.1]{CMMR26}.)} Let $\Delta \ge 2$, $\lambda \ge 1$, and $\varepsilon > 0$ be fixed. Whenever $p = p(n) \in [0, 1]$ satisfies $p(n) \ge \min(1,\, n^{-1/\lambda + \varepsilon})$, with high probability as $n \to \infty$ the random graph $G(n, p)$ contains a copy of every $n$-vertex simple graph $H$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$.

- \textup{(Sharp thresholds for bounded-degree, bipartite, and $K_r$-free graphs.)} Fix $\Delta \ge 2$ and $\varepsilon > 0$.

- If $p \ge n^{-2/(\Delta + 1) + \varepsilon}$, then with high probability $G(n, p)$ contains every $n$-vertex simple graph $H$ with $\Delta(H) \le \Delta$; conversely, if $p \ll n^{-2/(\Delta + 1)}$, then with high probability $G(n, p)$ contains no spanning $K_{\Delta+1}$-factor.

- If $p \ge n^{-(2\Delta - 1)/\Delta^2 + \varepsilon}$, then with high probability $G(n, p)$ contains every $n$-vertex bipartite graph $H$ with $\Delta(H) \le \Delta$; conversely, if $p \ll n^{-(2\Delta - 1)/\Delta^2}$, then with high probability $G(n, p)$ contains no spanning $K_{\Delta, \Delta}$-factor.

- \textup{(Complete exact $K_r$-free classification.)} Fix an integer $r \ge 3$ ($s := r - 1 \ge 2$), and define
\begin{align*}
  \lamKr(r, \Delta) &:= \sup\bigl\{m_1(H) : H \text{ is } K_r\text{-free},\; \Delta(H) \le \Delta\bigr\}, \\
  \lamTur(r, \Delta) &:= \max_{v \ge 2} \frac{\min\bigl(t_s(v),\, \lfloor \Delta v / 2 \rfloor\bigr)}{v - 1}.
\end{align*}
Set $v_0 := \lceil \frac{s\Delta}{s - 1} \rceil$, $v_{\mathrm{T}}(r, \Delta) := v_0 + \ind[2 \nmid \Delta v_0]$,
\begin{equation}
  \cE \;:=\; \bigl\{(r, \Delta) : r \ge 4 \text{ and } \Delta = (r - 2)(2m + 1) - 1 \text{ for an integer } m \ge 2\bigr\},
\end{equation}
and
\[
  \vKr(r, \Delta) \;:=\; \begin{cases}
    v_{\mathrm{T}}(r, \Delta) & \text{if } (r, \Delta) \notin \cE, \\
    v_0 + 1 + \ind\bigl[2 \nmid \Delta(v_0 + 1)\bigr] & \text{if } (r, \Delta) \in \cE,
  \end{cases}
\]
so that on $\cE$, $\vKr(r, \Delta)$ equals $s(2m + 1)$ when $2 \mid s$ and $s(2m + 1) + 1$ when $2 \nmid s$. Then $v^* := \vKr(r, \Delta) \in [3, 2\Delta]$ is the unique maximizing vertex order among all $K_r$-free graphs of maximum degree at most $\Delta$, $2 \mid \Delta v^*$, there exists an explicit $\Delta$-regular $K_r$-free graph $F_{r, \Delta}^*$ on $v^*$ vertices, and
\begin{equation}
\begin{aligned}
  \frac{\Delta^2}{2\Delta - 1} \;\le\; \lamKr(r, \Delta) &\;=\; \frac{\Delta\,v^*}{2(v^* - 1)} \\
  &\;\le\; \lamTur(r, \Delta) \;=\; \frac{\Delta\,v_{\mathrm{T}}}{2(v_{\mathrm{T}} - 1)} \;\le\; \frac{s\,\Delta^2}{2(s\Delta - s + 1)},
\end{aligned}
\end{equation}
with strict inequality $\lamKr(r, \Delta) < \lamTur(r, \Delta)$ if and only if $(r, \Delta) \in \cE$ (unique minimal pair $(r, \Delta) = (4, 9)$, where $\lamKr(4, 9) = \frac{24}{5} < \frac{63}{13} = \lamTur(4, 9)$). In particular, for $K_4$-free graphs ($r = 4$) and every integer $\Delta \ge 2$,
\begin{equation}
  \lamKr(4, \Delta) \;=\; \begin{dcases}
    \frac{3 q^2}{3 q - 1} & \text{if } \Delta = 2q \;\; (q \ge 1), \\[6pt]
    \frac{(4m + 3)(3m + 3)}{6m + 5} & \text{if } \Delta = 4m + 3 \;\; (m \ge 0), \\[6pt]
    \frac{20}{7} & \text{if } \Delta = 5, \\[6pt]
    \frac{(4m + 1)(3m + 2)}{6m + 3} & \text{if } \Delta = 4m + 1 \ge 9 \;\; (m \ge 2).
  \end{dcases}
\end{equation}
If $p \ge n^{-1/\lamKr(r, \Delta) + \varepsilon}$, then with high probability $G(n, p)$ contains every $n$-vertex $K_r$-free graph $H$ with $\Delta(H) \le \Delta$, whereas for $p \ll n^{-1/\lamKr(r, \Delta)}$ it fails with high probability to contain the spanning $F_{r, \Delta}^*$-factor.

### Self-contained consequences for rainbow hypergraphs, lower tails, and containers

The next three corollaries---together with Proposition~(prop:linear-container)---are proved completely from first principles on top of Theorem~(thm:main-cover)(a), requiring zero external preprints.

To state our simultaneous rainbow and uncoloured hypergraph theorems, we couple all palette sizes on one probability space. Sample $G \sim G^{(k)}(n, p)$ on $[n]$ and, independently of $G$, sample i.i.d.\ uniform labels $U_e \sim \Unif((0, 1])$ for all $e \in \binom{[n]}{k}$. For every integer palette size $Q \ge 1$, define the uniform edge-colouring $\chi_Q : \binom{[n]}{k} \to [Q]$ by $\chi_Q(e) := \lceil Q U_e \rceil$, so that for each fixed $Q \ge 1$ the colours $\{\chi_Q(e)\}$ are independent and uniform on $[Q]$, independently of $G$. For $U \subseteq [n]$ and a $k$-graph $H$, write $H \subseteq_{\rbw, Q} G[U]$ if $G[U]$ contains an isomorphic copy of $H$ whose edges receive pairwise distinct colours under $\chi_Q$ (note that $H \subseteq_{\rbw, Q} G[U]$ implies $H \subseteq G[U]$, and when $e(H) = 0$ the relation holds deterministically whenever $v(H) \le |U|$).

Throughout Corollaries~(cor:hypergraph-univ) and~(cor:lower-tails), keep $C_0 := 6{,}500$, and for integers $k \ge 2$, $\Delta \ge 1$ and reals $\eta \in (0, 1)$, $\delta_{\mathrm{col}} > 0$, $\alpha \in (0, 1]$, define
\begin{align*}
  \delta' &:= \min(\delta_{\mathrm{col}}, 1),
  \qquad
  \eta_{\mathrm{col}} := \frac{\delta'}{1 + \delta'} = \min\!\left(\frac{\delta_{\mathrm{col}}}{1 + \delta_{\mathrm{col}}},\; \frac{1}{2}\right), \\
  \eta_{\mathrm{eff}} &:= \min(\eta, \eta_{\mathrm{col}}) \in \left(0, \frac{1}{2}\right],
  \qquad
  K_1^{\rbw}(k, \Delta) := 144\,\Delta\,(k - 1)!\,4^k, \\
  C_{k, \Delta}^{\rbw} &:= 4\,C_0\,k(k + 1)\,K_1^{\rbw}(k, \Delta),
  \qquad
  C_{k, \Delta, \alpha}^{\rbw} := C_{k, \Delta}^{\rbw}\,\alpha^{-(k - 1)}, \\
  c_{k, \Delta, \eta, \delta_{\mathrm{col}}}^{\mathrm{Pois}} &:= \frac{\eta_{\mathrm{eff}}}{3\,k\,K_1^{\rbw}(k, \Delta)},
  \qquad
  c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}} := \frac{4}{3}\,C_0\,(k + 1)\,\eta_{\mathrm{eff}} = c_{k, \Delta, \eta, \delta_{\mathrm{col}}}^{\mathrm{Pois}}\,C_{k, \Delta}^{\rbw}.
\end{align*}
Notice that the threshold multipliers $C_{k, \Delta}^{\rbw}$ and $C_{k, \Delta, \alpha}^{\rbw}$ are completely independent of both $\eta$ and $\delta_{\mathrm{col}}$.

**Corollary (Optimal-palette simultaneous rainbow and uncoloured hypergraph universality at $(\ln n)^2$).** 
Fix integers $k \ge 2$ and $\Delta \ge 1$, and reals $\lambda > 0$, $\eta \in (0, 1)$, $\delta_{\mathrm{col}} > 0$, and $\alpha \in (0, 1]$. Set
\[
  n_0^{\rbw}(k, \Delta, \eta, \delta_{\mathrm{col}}, \alpha) := \max\!\left(3,\; \Delta,\; 2k,\; \left\lceil \exp\!\left(\frac{3(\Delta + 3)}{c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}\,\alpha}\right) \right\rceil\right).
\]
For every $n \ge n_0^{\rbw}(k, \Delta, \eta, \delta_{\mathrm{col}}, \alpha)$ and every $p \in (0, 1]$ satisfying $p \ge C_{k, \Delta, \alpha}^{\rbw}\,(\ln n)^2\,n^{-1/\lambda}$ (or any $p \in [0, 1]$ if $\lambda < \frac{1}{k - 1}$), the coupled randomly coloured hypergraph $(G, \{U_e\})$ satisfies, with probability at least $1 - \exp\bigl(-\frac{1}{4}\,c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}\,\alpha\,n\,(\ln n)^2\bigr)$, that simultaneously for every vertex subset $U \subseteq [n]$ of size $|U| \ge \alpha n$, every $k$-graph $H$ on at most $(1 - \eta)|U|$ vertices with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$, and every integer palette size $Q \ge \max\bigl(1, \lceil (1 + \delta_{\mathrm{col}}) e(H) \rceil\bigr)$, the induced sub-hypergraph $G[U]$ contains a $\chi_Q$-rainbow copy (and hence an uncoloured copy) of $H$.

For uncoloured containment alone, setting $\delta_{\mathrm{col}} = 1$ extends the statement to all $p \in [0, 1]$ with $p \ge \min\bigl(1,\, C_{k, \Delta, \alpha}^{\rbw}\,(\ln n)^2\,n^{-1/\lambda}\bigr)$. In particular:

- \textup{(Rainbow loose $k$-hyperforests at $\lambda = \frac{1}{k - 1}$.)} Whenever $p \in (0, 1]$ satisfies $p \ge\allowbreak C_{k, \Delta, \alpha}^{\rbw}(\ln n)^2 n^{-(k - 1)}$, with high probability every $G[U]$ ($|U| \ge \alpha n$) contains a $\chi_Q$-rainbow copy of every loose $k$-uniform hyperforest on at most $(1 - \eta)|U|$ vertices with $\Delta(H) \le \Delta$ for every $Q \ge \max\bigl(1, \lceil(1 + \delta_{\mathrm{col}}) e(H)\rceil\bigr)$, matching the single-edge isolation scale $n^{-(k - 1)}\ln n$ up to a single $\ln n$ factor.

- \textup{(Exact general and $k$-partite bounded-degree $k$-graph thresholds.)} Let $v_0 \ge k$ be the largest integer with $\binom{v_0 - 1}{k - 1} \le \Delta$, set $v_1 := k\lceil (v_0 + 1)/k \rceil$, and set $s_0 := \lfloor \Delta^{1/(k - 1)} \rfloor \ge 1$. Then $\lambda_{\max}(k, \Delta) := \max_{H : \Delta(H) \le \Delta} m_1(H)$ and the $k$-partite maximum $\lambda_{k\text{-}\mathrm{part}}(k, \Delta) := \max\{m_1(H) : H \text{ is } k\text{-partite},\; \Delta(H) \le \Delta\}$ (cf.\ \cite[Theorems~1.3(1) and~1.5(1)]{Le26}) equal the exact rational maxima
\begin{equation}
\begin{aligned}
  \lambda_{\max}(k, \Delta) &\;=\; \max\!\left(\frac{\binom{v_0}{k}}{v_0 - 1},\; \max_{v_0 + 1 \le v \le v_1} \frac{\lfloor \Delta v / k \rfloor}{v - 1}\right) \;\le\; \frac{\Delta\,v_0}{k(v_0 - 1)} \;\le\; \frac{\Delta}{k - 1}, \\
  \lambda_{k\text{-}\mathrm{part}}(k, \Delta) &\;=\; \max\!\left(\frac{s_0^k}{k s_0 - 1},\; \frac{\Delta(s_0 + 1)}{k(s_0 + 1) - 1}\right),
\end{aligned}
\end{equation}
with $\lambda_{\max}(2, \Delta) = \frac{\Delta + 1}{2}$, $\lambda_{2\text{-}\mathrm{part}}(2, \Delta) = \frac{\Delta^2}{2\Delta - 1}$, and $\lambda_{\max}(k, \Delta) = \frac{\Delta m}{k(m - 1)}$ whenever $\Delta = \binom{m - 1}{k - 1}$.

At $p \in (0, 1]$ with $p \ge C_{k, \Delta, \alpha}^{\rbw}(\ln n)^2 n^{-1/\lambda_{\max}(k, \Delta)}$ (respectively $n^{-1/\lambda_{k\text{-}\mathrm{part}}(k, \Delta)}$, or $n^{-1/\lamKr(r, \Delta)}$ for $K_r$-free graphs when $k = 2$, $\Delta \ge 2$, and $r \ge 3$), with high probability every $G[U]$ ($|U| \ge \alpha n$) contains a $\chi_Q$-rainbow copy of every $k$-graph (respectively $k$-partite $k$-graph, or $K_r$-free graph) on at most $(1 - \eta)|U|$ vertices with $\Delta(H) \le \Delta$ for all $Q \ge \max\bigl(1, \lceil(1 + \delta_{\mathrm{col}}) e(H)\rceil\bigr)$, whereas below each threshold $G^{(k)}(n, p)$ omits with high probability an uncoloured almost-spanning factor of the corresponding extremizer. For all $k \ge 3$, this improves the $n^{-1/\Delta}$ exponent of Parczyk and Person~\cite{PP16} by a factor of $k - 1$ to $k$ and pins down the optimal exponent up to $(\ln n)^2$.

For any $k$-graph $H$ with $e(H) \ge 1$, integer $n \ge 1$, and real $\tilde{q} > 0$, let $\Phi_H(n, \tilde{q}) := \min\{n^{v(F)} \tilde{q}^{e(F)} : F \subseteq H,\; e(F) \ge 1\}$ denote Janson's functional~\cite{Jan90}. Pairing Theorem~(thm:main-cover)(a)'s linear $5 r_0$ branch with its component-localized global branch upgrades individual lower tails to log-free thresholds and constant-factor Harris sharpness for every fixed $k$-graph $H$, while preserving the full simultaneous rainbow and uncoloured $m_1$-to-$m_{(k)}$ universal lower tails.

**Corollary (Log-free individual Janson-type and simultaneous universal rainbow lower tails).** 
Fix integers $k \ge 2$ and $\Delta \ge 1$, vertex slack $\eta \in (0, 1)$, and colour slack $\delta_{\mathrm{col}} > 0$. For $n \ge 3$ and $p \in (0, 1]$, put $\tilde{q} := \frac{p}{C_{k, \Delta}^{\rbw}(\ln n)^2}$, and for any $k$-graph $H$ with $e(H) \ge 1$ define
\[
  L_H(n) := \min\bigl(10\,e(H),\; 4\,C_0\,k(k + 1)\,(\ln n)^2\bigr),
  \qquad
  \tilde{q}_H := \frac{p}{L_H(n)\,K_1^{\rbw}(k, \Delta)} \;\ge\; \tilde{q}.
\]

- \textup{(Individual rainbow and uncoloured Janson-type bound, log-free for fixed $H$.)} For every $k$-graph $H$ with $v(H) \le (1 - \eta) n$, $\Delta(H) \le \Delta$, and $e(H) \ge 1$ (forcing $n > v(H) \ge k \ge 2$), every integer $Q \ge \lceil(1 + \delta_{\mathrm{col}}) e(H)\rceil$, and every $p \in (0, 1]$ with $\Phi_H(n, \tilde{q}_H) \ge n$ (in particular, whenever $p \ge \min\bigl(10\,e(H)\,K_1^{\rbw}(k, \Delta),\allowbreak\; C_{k, \Delta}^{\rbw}(\ln n)^2\bigr)\,n^{-1/m_1(H)}$),
\begin{equation}
\begin{aligned}
  \Prb\bigl(H \not\subseteq G^{(k)}(n, p)\bigr)
  &\;\le\; \Prb\bigl(H \not\subseteq_{\rbw, Q} G^{(k)}(n, p)\bigr) \\
  &\;\le\; \exp\!\left(-c_{k, \Delta, \eta, \delta_{\mathrm{col}}}^{\mathrm{Pois}}\,\frac{p}{\tilde{q}_H}\,\Phi_H(n, \tilde{q}_H)\right) \\
  &\;\le\; \exp\!\Bigl(-c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}\,(\ln n)^2\,\Phi_H(n, \tilde{q})\Bigr).
\end{aligned}
\end{equation}
Conversely, for every $p \in (0, 1/2]$ and every $F_* \subseteq H$ with $e(F_*) \ge 1$, we have
\begin{align*}
  \Prb\bigl(H \not\subseteq_{\rbw, Q} G^{(k)}(n, p)\bigr)
  &\;\ge\; \Prb\bigl(H \not\subseteq G^{(k)}(n, p)\bigr) \\
  &\;\ge\; \exp\bigl(-2\,\Phi_H(n, p)\bigr) \;\ge\; \exp\bigl(-2\,n^{v(F_*)}\,p^{e(F_*)}\bigr),
\end{align*}
matching the rainbow upper bound's log-probability up to a pure constant factor depending only on $(k, \Delta, \eta, \delta_{\mathrm{col}}, e(H))$ (with zero polylogarithmic loss and log-free threshold) for every fixed $k$-graph $H$.

- \textup{(Simultaneous universal rainbow and uncoloured lower tail across all $H$ and $Q$.)} Let $\lambda_1 \ge \frac{1}{k - 1}$ and $\lambda_k \ge 0$, and let $\cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k)$ be the set of all $k$-graphs $H$ on at most $(1 - \eta) n$ vertices with $\Delta(H) \le \Delta$, $m_1(H) \le \lambda_1$, and $m_{(k)}(H) \le \lambda_k$. For every $n \ge n_0^{\mathrm{tail}}(k, \Delta, \eta, \delta_{\mathrm{col}}) := \max\bigl(3, \Delta, 2k, \lceil \exp(\frac{3(\Delta + 2)}{c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}}) \rceil\bigr)$ and every $p \in (0, 1]$ with $p \ge C_{k, \Delta}^{\rbw}(\ln n)^2 n^{-1/\lambda_1}$:

- If $\lambda_k > \lambda_1$ and $C_{k, \Delta}^{\rbw}(\ln n)^2 n^{-1/\lambda_1} \le p < C_{k, \Delta}^{\rbw}(\ln n)^2 n^{-1/\lambda_k}$, then setting $\beta := \frac{(k - 1)\lambda_k - 1}{\lambda_k - \lambda_1} > 0$,
\begin{equation}
\begin{aligned}
  &\Prb\Bigl(\exists H \in \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k),\; \exists Q \ge \max\bigl(1, \lceil(1 + \delta_{\mathrm{col}}) e(H)\rceil\bigr),\; H \not\subseteq_{\rbw, Q} G\Bigr) \\
  &\qquad\;\le\; \exp\!\left(-\frac{c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}}{4}\,(\ln n)^2\,n\,\bigl(n\,\tilde{q}^{\lambda_1}\bigr)^\beta\right).
\end{aligned}
\end{equation}

- If $\lambda_k \le \lambda_1$ (covering $k$-matchings, loose $k$-hyperforests, $e(H) \le 1$, and all $d$-degenerate $k$-graphs for $d \ge 1$) or if $\lambda_k > \lambda_1$ and $p \ge C_{k, \Delta}^{\rbw}(\ln n)^2 n^{-1/\lambda_k}$, then the polylogarithmic factor cancels identically in the exponent:
\begin{equation}
\begin{aligned}
  &\Prb\Bigl(\exists H \in \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k),\; \exists Q \ge \max\bigl(1, \lceil(1 + \delta_{\mathrm{col}}) e(H)\rceil\bigr),\; H \not\subseteq_{\rbw, Q} G\Bigr) \\
  &\qquad\;\le\; \exp\!\left(-\frac{c_{k, \Delta, \eta, \delta_{\mathrm{col}}}^{\mathrm{Pois}}}{4}\,n^k p\right).
\end{aligned}
\end{equation}

For a hypergraph $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$ and $q_0 > 0$, define the *minimum fractional cover weight*
\[
  \tau_{q_0}^*(\cF) := \inf\left\{\sum_{\emptyset \neq S \subseteq V_0} y_S\,q_0^{|S|} : y_S \ge 0,\; \sum_{\emptyset \neq S \subseteq E} y_S \ge 1 \text{ for all } E \in \cF\right\},
\]
with $\tau_{q_0}^*(\emptyset) := 0$. For $\cF \neq \emptyset$ and $W > 0$, a probability measure $\mu$ on $\cF$ is *$(q_0, W)$-spread* if $\mu(\{E \in \cF : S \subseteq E\}) \le W^{-1} q_0^{|S|}$ for every nonempty $S \subseteq V_0$.

**Corollary (Spread large deviations and sublinear / single-log bounds on Question~7.1).** 
Adopt the notation of Theorem~(thm:main-cover) ($\cF_0 = \Min(\cF) = \bigsqcup_{\alpha \in \cA} \cF_{0, \alpha}$, $N_{\mathrm{cc}}$, $r_0$, $\Delta_0$, $M_{\mathrm{cc}}$, $X_{\mathrm{cc}}$, $K_*(\cF_0)$).

- \textup{(Fractional-cover and $(q_0, W)$-spread-measure large deviations.)} For every $q_0 > 0$ and every $p \in (0, 1)$ satisfying either $p \ge K_*(\cF_0)\,q_0$ or $\min(p, \frac{1}{2\Delta_0}) \ge 900\ln(e r_0 \Delta_0)\,q_0$,
\begin{equation}
  M_p(\cF) \;\ge\; \frac{2\bigl(-\ln(1 - p)\bigr)}{3\,q_0}\,\tau_{q_0}(\cF) \;\ge\; \frac{2\bigl(-\ln(1 - p)\bigr)}{3\,q_0}\,\tau_{q_0}^*(\cF) \;\ge\; \frac{2\,p}{3\,q_0}\,\tau_{q_0}^*(\cF),
\end{equation}
and under the hypotheses of Theorem~(thm:main-cover)(b) the prefactor improves to $(1 - \varepsilon)$. In particular, if $\cF \neq \emptyset$ supports a $(q_0, W)$-spread probability measure ($W > 0$), then $\tau_{q_0}^*(\cF) \ge W$ and $\Prb(V_p \in \cI(\cF)) \le (1 - p)^{\frac{2}{3 q_0} W} \le \exp(-\frac{2p}{3 q_0} W)$.

- \textup{(Sublinear $(1 + o(1))\frac{r}{\ln(e r)}$ and componentwise small-$M_p$ / bounded-degree single-log Question~7.1 bounds.)} Define $K_{\mathrm{sub}}(1) := 1$, $K_{\mathrm{sub}}(2) := \frac{1753}{1000} = 1.753$, $K_{\mathrm{sub}}(3) := \frac{1181}{500} = 2.362$, and for $r_0 \ge 4$,
\begin{equation}
  K_{\mathrm{sub}}(r_0) \;:=\; \min\!\left(\frac{3\,r_0}{\ln(e\,r_0)},\;\; \frac{r_0 - 1}{\ln\!\bigl(\frac{r_0 - 1}{\ln(e(r_0 - 1))}\bigr)}\right) \;=\; \bigl(1 + o(1)\bigr)\,\frac{r_0}{\ln(e\,r_0)}.
\end{equation}
Set
\begin{align*}
  K_{\mathrm{poly}}(\cF_0) &:= \min\bigl(6{,}500(\ln N_{\mathrm{cc}})\ln(e r_0),\; 1{,}800\Delta_0\ln(e r_0\Delta_0),\; 20{,}000 X_{\mathrm{cc}}\bigr), \\
  K_{\mathrm{CS}}(\cF_0) &:= \min\bigl(K_{\mathrm{sub}}(r_0),\, K_{\mathrm{poly}}(\cF_0)\bigr).
\end{align*}
For each $p \in [0, 1]$ and each component $\cF_{0, \alpha}$ (of effective rank $r_{0, \alpha} \le r_0$), put
\[
  K_{\mathrm{CS}}(\cF_{0, \alpha}; p) \;:=\; \begin{cases}
    \min\bigl(K_{\mathrm{CS}}(\cF_{0, \alpha}),\, 450\ln(e r_{0, \alpha})\bigr) & \begin{aligned}[t] &\text{if } p \in (0, 1) \text{ and} \\ &M_{\min(p, 2/3)}(\cF_{0, \alpha}) \le \ln\bigl(450\ln(e r_{0, \alpha})\bigr), \end{aligned} \\[4pt]
    K_{\mathrm{CS}}(\cF_{0, \alpha}) & \text{otherwise},
  \end{cases}
\]
and set $K_{\mathrm{CS}}(\cF_0; p) := \max\bigl(\{1\} \cup \{K_{\mathrm{CS}}(\cF_{0, \alpha}; p) : \alpha \in \cA\}\bigr) \le K_{\mathrm{CS}}(\cF_0)$. For every $p \in [0, 1]$, there exists a cover $\cG \subseteq 2^{\Vact(\cF_0)} \setminus \{\emptyset\} \subseteq 2^{V_0} \setminus \{\emptyset\}$ of $\cF$ satisfying
\begin{equation}
  \Prb\bigl(\cF[V_p] = \emptyset\bigr) \;\le\; \exp\!\bigl(-w_{p / K_{\mathrm{CS}}(\cF_0; p)}(\cG)\bigr) \;\le\; \exp\!\bigl(-w_{p / K_{\mathrm{CS}}(\cF_0)}(\cG)\bigr),
\end{equation}
and for every $p \in (0, 1)$ at scale $q_* := p / K_{\mathrm{poly}}(\cF_0)$, there exists a cover $\cG_* \subseteq 2^{\Vact(\cF_0)} \setminus \{\emptyset\}$ of $\cF$ satisfying the boosted bound $\Prb(\cF[V_p] = \emptyset) \le \exp\bigl(-\frac{2}{3} K_{\mathrm{poly}}(\cF_0)\,w_{q_*}(\cG_*)\bigr)$.

Let $K^*(r)$ be the optimal universal constant in Question~7.1 of Campos and Samotij~\cite{CS26}, namely the infimum of all $K > 0$ such that every finite $r$-bounded hypergraph $\cF$ and every $p \in [0, 1]$ admit a cover $\cG$ of $\cF$ with $\Prb(\cF[V_p] = \emptyset) \le \exp(-w_{p/K}(\cG))$. Corollary~(cor:spread-cs71)(ii) unconditionally breaks the linear $O(r)$ barrier (improving on $O(r^2)$ in~\cite[Proposition~1.1]{CS26}), giving $K^*(r) \le (1 + o(1))\frac{r}{\ln(e r)} = o(r)$ across all $(N_0, \Delta_0)$, exact $K^*(1) = 1$, $1.5850 \le K^*(2) \le 1.753$, and $1.95349 \le K^*(3) \le 2.362$. Moreover, it achieves $O_A((\ln(e r))^2)$ whenever $N_{\mathrm{cc}} \le (e r)^A$, and attains the sharp single-log rate $\Theta(\ln(e r_0))$ whenever $\Delta_0 = O(1)$ (arbitrary $N_0$), whenever $\Delta_0 \le (e r_0)^A$ with $M_{\mathrm{cc}} \le \exp(B(\ln(e r_0))^2)$, or across all $p \in (0, 1)$ whenever every component satisfies $M_{\min(p, 2/3)}(\cF_{0, \alpha}) \le\allowbreak \ln(450\ln(e r_{0, \alpha}))$. In Section~(subsec:containers), Proposition~(prop:linear-container) further transfers all four component-localized regimes of $K_*(\cH_0)$ linearly to $\delta$-floor-free hypergraph containers for any $n$-vertex hypergraph $\cH$ (with $\cH_0 := \Min(\cH)$), yielding fingerprints of size at most $\frac{3 K_*(\cH_0) q n}{2\delta}$.

### Architecture of the proof

Passing to $\cF_0 = \Min(\cF)$ and decomposing into $2$-section connected components splits both $M_p(\cF_0)$ and $\tau_q(\cF_0)$ additively, reducing Theorem~(thm:main-cover) to a single connected antichain. Under the logarithmic density coordinate $u = -\ln(1 - \rho)$, hard-core calculus (Lemma~(lem:hardcore)) identifies the $u$-derivative of $M_\rho(\cH)$ with the expected number $B_\rho(\cH)$ of blocked vertices under the hard-core measure, proves via the KL chain rule that the unnormalized slack $(-\ln(1 - \rho))B_\rho(\cH) - M_\rho(\cH)$ is nonnegative, and supplies a Harris marginal lower bound whenever $\rho < \frac{1}{2\Delta_0}$. Two elementary boundary tools close the extremes: a minimal-residual bijection coupled with sharpened antiderivatives (Lemma~(lem:small-edge)) yields both the integer-optimal linear branch $5 r_0$ and the $(1 + o(1))\frac{r_0}{\ln(e r_0)}$ Question~7.1 bound while serving as the base of every rank induction, and a single-log Park--Pham sprinkle bound (Lemma~(lem:park-pham)) closes both the small-$M_\rho$ boundary and the componentwise small-$M_p$ single-log regime.

In the main regime, tracking the unnormalized slack eliminates $\gamma$-thinning drift identically while shrinking maps preserve degree, edge count, and component sizes (Lemma~(lem:thinning)). Unified cliff switching (Lemma~(lem:cliff-switching)) absorbs into a single cover family both full top-window edges with a high-marginal codimension-$1$ subset and proper-subset marginal drops, capping the switching fiber simultaneously by a global vertex bound and a local-degree bound so that every surviving top edge has uniformly small hard-core marginals on all large proper subsets (Lemma~(lem:uniform-bad)).

Below $\frac{1}{2\Delta_0}$, the Harris marginal bound places every top edge directly into the cliff family, closing the bounded-degree single-log regime without an outer decision tree (Proposition~(prop:harris-thinning)). Above $\frac{1}{2\Delta_0}$ or globally, a filtration-free one-pass finite-tree recursion (Proposition~(prop:backward-tree)) pairs a linear fugacity schedule, a two-rule outer decision tree (Theorem~(thm:outer-tree)), and an Abel-summation stall lemma (Lemma~(lem:abel-stall)) with plain 1D Lagrange Mean Value Theorem extraction to prove Theorem~(thm:main-cover)(a)--(b). Section~(sec:spanning) deduces Theorem~(thm:spanning)---isolating~\cite[Lemmas~2.9--2.10]{CMMR26} in Subsection~(subsec:cmmr-deduction) as the paper's sole external-preprint dependency---and Sections~(sec:hypergraph-univ)--(sec:spread-containers) prove Corollaries~(cor:hypergraph-univ)--(cor:spread-cs71) and Proposition~(prop:linear-container) from first principles.

**Remark (Note added).** 
On December 16--17, 2026 (the same day our first preprint appeared), Jie Han and Feihao Zhan~\cite{HZ26} independently resolved Conjecture~5.1 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} for graphs ($k = 2$) via polynomial transfer, achieving a single $\log n$ factor and polynomial failure probability $n^{-A}$ along with sharp $\log n$ powers for monotone classes with a density gap and bounded-degree planar graphs (and announcing an application to~\cite[Conjecture~1.3]{CC26}).

Our proof is independent of~\cite{HZ26}; beyond Theorem~(thm:spanning)(a), it proves Theorem~(thm:main-cover), Theorem~(thm:spanning)(b)(iii), Corollaries~(cor:hypergraph-univ)--(cor:spread-cs71), and Proposition~(prop:linear-container).

## Hard-Core Calculus, Antiderivative Small-Edge Bounds, Single-Log Sprinkling, and Zero-Drift \texorpdfstring{$\gamma$
{gamma}-Thinning}

Throughout Sections~(sec:primitives)--(sec:backward), fix a finite set $V$, an integer $j \ge 0$, and a hypergraph $\cH \subseteq 2^V \setminus \{\emptyset\}$. Write $\binom{|V|}{\le j} := \sum_{b=0}^{j} \binom{|V|}{b}$. For $\rho \in (0, 1)$, denote by $\pi_\rho^V := \mathrm{Ber}(\rho)^{\otimes V}$ the product-Bernoulli distribution on $2^V$ with point masses $\pi_\rho^V(Y) := \rho^{|Y|}(1 - \rho)^{|V| - |Y|}$. Setting $\lambda_\rho := \frac{\rho}{1 - \rho} > 0$, the hard-core partition function $Z_{\cH}(\lambda_\rho) := \sum_{Y \in \cI(\cH)} \lambda_\rho^{|Y|} \ge 1$ defines the hard-core measure $\mu_\rho^{\cH}(Y) := \lambda_\rho^{|Y|} / Z_{\cH}(\lambda_\rho)$ on $\cI(\cH)$, which is the conditional law of $V_\rho(V) \sim \pi_\rho^V$ given $\cI(\cH)$ and satisfies $e^{-M_\rho(\cH)} = (1 - \rho)^{|V|} Z_{\cH}(\lambda_\rho) \in (0, 1]$.

For $Y \in \cI(\cH)$, define the *blocked vertex set* $U_{\cH}(Y) := \{u \in V \setminus Y : Y \cup \{u\} \notin \cI(\cH)\}$. For any $I \subseteq V$, put $p_I^{\cH, \rho} := \Prb_{Y \sim \mu_\rho^{\cH}}(I \subseteq Y)$; for $v \in V$, put $b_v(\cH, \rho) := \Prb_{Y \sim \mu_\rho^{\cH}}(v \in U_{\cH}(Y))$, $B_\rho(\cH) := \sum_{v \in V} b_v(\cH, \rho) = \Ex_{Y \sim \mu_\rho^{\cH}}[|U_{\cH}(Y)|] \ge 0$, and define the *normalized* and *unnormalized hard-core KL slacks*
\begin{equation}
\begin{aligned}
  \tD(\cH, \rho) &:= B_\rho(\cH) - \frac{M_\rho(\cH)}{-\ln(1 - \rho)}, \\
  D(\cH, \rho) &:= \bigl(-\ln(1 - \rho)\bigr)\,\tD(\cH, \rho) = \bigl(-\ln(1 - \rho)\bigr)\,B_\rho(\cH) - M_\rho(\cH).
\end{aligned}
\end{equation}
When $\cH = \emptyset$, we have $\mu_\rho^\emptyset = \pi_\rho^V$ and $B_\rho(\emptyset) = M_\rho(\emptyset) = \tD(\emptyset, \rho) = D(\emptyset, \rho) = 0$. For $x \in [0, 1]$ and $y \in (0, 1)$, set $\dKL(x \,\|\, y) := x\ln\frac{x}{y} + (1 - x)\ln\frac{1 - x}{1 - y}$ (with $0\ln 0 := 0$).

A natural first attempt to compare $M_\rho(\cH)$ and $B_\rho(\cH)$ would ask whether $\rho \mapsto B_\rho(\cH)$ is nondecreasing (so that $u \mapsto M_{1 - e^{-u}}(\cH)$ would be convex). That fails even on stars: on $K_{1, 200}$, $B_\rho$ exceeds $1.1351$ at $\lambda_\rho = 0.01$ before decreasing to $1$ as $\rho \to 1$. Nevertheless, the chain rule of relative entropy yields the star-shaped bound $M_\rho(\cH) \le -\ln(1 - \rho)\,B_\rho(\cH)$, which gives $D(\cH, \rho) \ge 0$ and slope monotonicity without assuming convexity.

**Lemma (Hard-core calculus and Harris marginal lower bound).** 
For every finite set $V$, every hypergraph $\cH \subseteq 2^V \setminus \{\emptyset\}$, and every $\rho \in (0, 1)$:

- For every $v \in V$, $b_v(\cH, \rho) = 1 - p_{\{v\}}^{\cH, \rho}/\rho \in [0, 1]$ (in particular, $p_{\{v\}}^{\cH, \rho} \le \rho$), and $B_\rho(\cH) = |V| - \Ex_{\mu_\rho^{\cH}}[|Y|]/\rho$.

- $\frac{d}{d\rho} M_\rho(\cH) = \frac{B_\rho(\cH)}{1 - \rho}$. Equivalently, defining $h_{\cH}(u) := M_{1 - e^{-u}}(\cH)$ for $u > 0$ with $h_{\cH}(0) := 0$, the function $h_{\cH}$ is continuous on $[0, \infty)$ and differentiable on $(0, \infty)$ with $h_{\cH}'(u) = B_{1 - e^{-u}}(\cH)$.

- $M_\rho(\cH) \le -\ln(1 - \rho)\,B_\rho(\cH)$ (hence $0 \le \tD(\cH, \rho) \le B_\rho(\cH)$ and $D(\cH, \rho) \ge 0$), and the map $\rho \mapsto \frac{M_\rho(\cH)}{-\ln(1 - \rho)}$ is nondecreasing on $(0, 1)$.

- \textup{(Harris marginal lower bound.)} For every $\Delta_0 \ge \max(1, \Delta(\cH))$ and every $J \in \cI(\cH) \setminus \{\emptyset\}$,
\begin{equation}
  p_J^{\cH, \rho} \;\ge\; \rho^{|J|} \prod_{\substack{E \in \cH \\ E \cap J \neq \emptyset}} \bigl(1 - \rho^{|E \setminus J|}\bigr) \;\ge\; \rho^{|J|}\,(1 - \rho)^{|J|\,\Delta_0},
\end{equation}
which satisfies $p_J^{\cH, \rho} > \bigl(\frac{1}{2}\rho\bigr)^{|J|}$ whenever $\rho \in \bigl(0, \frac{1}{2\Delta_0}\bigr)$.

**Proof.** 
To prove~(1), fix $v \in V$ and partition $\cI(\cH)$ into $\cI_v^{\mathrm{in}} := \{Y \in \cI(\cH) : v \in Y\}$, $\cI_v^{\mathrm{free}} := \{Y \in \cI(\cH) : v \notin Y,\, Y \cup \{v\} \in \cI(\cH)\}$, and $\cI_v^{\mathrm{blk}} := \{Y \in \cI(\cH) : v \in U_{\cH}(Y)\}$. Because $\cI(\cH)$ is downward-closed, $Y \mapsto Y \setminus \{v\}$ is a bijection from $\cI_v^{\mathrm{in}}$ onto $\cI_v^{\mathrm{free}}$ satisfying $\mu_\rho^{\cH}(Y) = \lambda_\rho\,\mu_\rho^{\cH}(Y \setminus \{v\})$. Hence $\mu_\rho^{\cH}(\cI_v^{\mathrm{free}}) = \frac{1 - \rho}{\rho} p_{\{v\}}^{\cH, \rho}$, and summing the three parts yields $1 = \frac{p_{\{v\}}^{\cH, \rho}}{\rho} + b_v(\cH, \rho)$, giving $b_v(\cH, \rho) = 1 - p_{\{v\}}^{\cH, \rho}/\rho \in [0, 1]$. Summing over $v \in V$ gives $B_\rho(\cH) = |V| - \Ex_{\mu_\rho^{\cH}}[|Y|]/\rho$.

For~(2), differentiating $M_\rho(\cH) = -|V|\ln(1 - \rho) - \ln Z_{\cH}(\lambda_\rho)$ using $d\lambda_\rho/d\rho = (1 - \rho)^{-2}$ and $\frac{d}{d\lambda_\rho}\ln Z_{\cH}(\lambda_\rho) = \Ex_{\mu_\rho^{\cH}}[|Y|]/\lambda_\rho$ gives $\frac{d}{d\rho} M_\rho(\cH) = \frac{B_\rho(\cH)}{1 - \rho}$. Since $h_{\cH}(u) = |V| u - \ln Z_{\cH}(e^u - 1)$ with $Z_{\cH}(0) = 1$, $h_{\cH}$ is continuous on $[0, \infty)$ with $h_{\cH}(0) = 0$, and $t(u) := 1 - e^{-u}$ obeys $t'(u) = 1 - t(u)$, giving $h_{\cH}'(u) = B_{1 - e^{-u}}(\cH)$.

For~(3), the case $|V| = 0$ is trivial. Otherwise enumerate $V = \{v_1, \dots, v_n\}$, set $V_{<k} := \{v_1, \dots, v_{k-1}\}$ and $V_{\ge k} := \{v_k, \dots, v_n\}$, and write $Y_{<k} := Y \cap V_{<k}$. Because $\mu_\rho^{\cH}(Y) / \pi_\rho^V(Y) = e^{M_\rho(\cH)}$ on $\cI(\cH)$, the chain rule of relative entropy against $\pi_\rho^V = \bigotimes_{k=1}^n \mathrm{Ber}(\rho)$ gives
\begin{equation}
  M_\rho(\cH) \;=\; \DKL\bigl(\mu_\rho^{\cH} \,\big\|\, \pi_\rho^V\bigr) \;=\; \sum_{k=1}^{n} \Ex_{Y_{<k} \sim \mu_\rho^{\cH}}\Bigl[\dKL\bigl(q_k(Y_{<k}) \,\big\|\, \rho\bigr)\Bigr],
\end{equation}
where $q_k(Y_{<k}) := \Prb_{\mu_\rho^{\cH}}(v_k \in Y \mid Y \cap V_{<k} = Y_{<k})$.

For any prefix $Y_{<k}$ occurring with positive probability, downward closure gives $Y_{<k} \in \cI(\cH)$, and an extension $Z \subseteq V_{\ge k}$ satisfies $Y_{<k} \sqcup Z \in \cI(\cH)$ if and only if no edge $E \in \cH$ with $E \cap V_{<k} \subseteq Y_{<k}$ obeys $E \setminus Y_{<k} \subseteq Z$. Hence $(Y \cap V_{\ge k} \mid Y \cap V_{<k} = Y_{<k}) \sim \mu_\rho^{\cH'}$ on $V_{\ge k}$ for the filtered contraction
\[
  \cH' := \Min\bigl\{E \setminus Y_{<k} : E \in \cH,\; E \cap V_{<k} \subseteq Y_{<k}\bigr\} \subseteq 2^{V_{\ge k}} \setminus \{\emptyset\},
\]
so part~(1) yields $q_k(Y_{<k}) = p_{\{v_k\}}^{\cH', \rho} \in [0, \rho]$.

Convexity of $x \mapsto \dKL(x \,\|\, \rho)$ on $[0, \rho]$ (with $\dKL(\rho \,\|\, \rho) = 0$ and $\dKL(0 \,\|\, \rho) = -\ln(1 - \rho)$) gives $\dKL(x \,\|\, \rho) \le (1 - x/\rho)(-\ln(1 - \rho))$. Averaging into~(eq:hc-kl) proves $M_\rho(\cH) \le -\ln(1 - \rho)\,B_\rho(\cH)$, so~(eq:B-and-D) yields $0 \le \tD(\cH, \rho) \le B_\rho(\cH)$ and $D(\cH, \rho) \ge 0$, while differentiating via part~(2) gives $\frac{d}{d\rho}\bigl(\frac{M_\rho(\cH)}{-\ln(1 - \rho)}\bigr) = \frac{D(\cH, \rho)}{(1 - \rho)(\ln(1 - \rho))^2} \ge 0$ on $(0, 1)$.

For~(4), fix $J \in \cI(\cH) \setminus \{\emptyset\}$ and split $\cH = \cH_{\mathrm{touch}} \sqcup \cH_{\mathrm{far}}$, where $\cH_{\mathrm{touch}} := \{E \in \cH : E \cap J \neq \emptyset\}$ has $|\cH_{\mathrm{touch}}| \le |J|\Delta_0$ and $|E \setminus J| \ge 1$ for every $E \in \cH_{\mathrm{touch}}$. Independence of $V_\rho(J)$ and $V_\rho(V \setminus J)$ followed by Harris's inequality on the downward-closed events in $2^{V \setminus J}$ gives
\begin{align*}
  \Prb\bigl(J \subseteq V_\rho(V) \in \cI(\cH)\bigr)
  &\;=\; \rho^{|J|}\,\Prb\!\left(V_\rho(V \setminus J) \in \cI(\cH_{\mathrm{far}}) \;\wedge\; \bigwedge_{E \in \cH_{\mathrm{touch}}} \{E \setminus J \nsubseteq V_\rho(V \setminus J)\}\right) \\
  &\;\ge\; \rho^{|J|}\,\Prb\bigl(V_\rho(V) \in \cI(\cH_{\mathrm{far}})\bigr)\prod_{E \in \cH_{\mathrm{touch}}}\bigl(1 - \rho^{|E \setminus J|}\bigr) \\
  &\;\ge\; \Prb\bigl(V_\rho(V) \in \cI(\cH)\bigr)\,\rho^{|J|}\prod_{E \in \cH_{\mathrm{touch}}}\bigl(1 - \rho^{|E \setminus J|}\bigr).
\end{align*}
Dividing by $\Prb(V_\rho(V) \in \cI(\cH)) > 0$ yields~(eq:harris-marg), and for $\rho < \frac{1}{2\Delta_0}$, Bernoulli's inequality gives $(1 - \rho)^{\Delta_0} \ge 1 - \Delta_0\rho > \frac{1}{2}$.

Next we establish the minimal-residual bijection and extract two sharp antiderivative bounds from the resulting differential inequality $h_{\cG}'(u) \ge \frac{a/u}{e^{a/u} - 1}\frac{\tau_q(\cG)}{q}$ ($a := (r_0 - 1)q$) using only the 1D Lagrange Mean Value Theorem. Combining the binomial average $\frac{(1+x)^\tau - 1}{\tau x} \le \frac{e^{(r_0 - 1)x} - 1}{(r_0 - 1)x}$ with $\frac{a/u}{e^{a/u} - 1} > 1 - \frac{a}{2u}$ (instead of $e^{-a/u} \ge 1 - \frac{a}{u}$) reduces the $a/u$ loss coefficient from $1$ to $\frac{1}{2}$ and yields the small-edge threshold $5\,r_0$, which is integer-optimal for this differential inequality since $\frac{1}{4}\int_0^4 \frac{1/v}{e^{1/v} - 1}\,dv \approx 0.663924 < \frac{2}{3}$. Simultaneously, the $[0/1]$-Pad\'e antiderivative $f_0(u) := \frac{a u}{a + u} e^{-a / u}$ achieves the exact constant-$1$ asymptotics $(1 + o(1))\frac{r_0}{\ln(e r_0)}$ for Question~7.1.

**Lemma (Minimal-residual bijection and antiderivative small-edge and Question~7.1 bounds).** 
Let $\cG \subseteq 2^V \setminus \{\emptyset\}$ be an $r_0$-bounded hypergraph on a finite set $V$ ($r_0 \ge 1$).

- \textup{(Minimal-residual bijection.)} When $\cG \neq \emptyset$, define $\cK_{\cG}(Y) := \Min\{E \setminus Y : E \in \cG\} \subseteq 2^V \setminus \{\emptyset\}$ for each $Y \in \cI(\cG)$, and $T_{\cG}(Z) := \bigcap\{E \in \cG : E \subseteq Z\}$ with $\tau_{\cG}(Z) := |T_{\cG}(Z)| \in \{0, 1, \dots, r_0\}$ for each $Z \subseteq V$ with $Z \notin \cI(\cG)$. Then $(Y, B) \mapsto (Y \sqcup B, B)$ is a bijection between
\begin{align*}
  \Omega_1(\cG) &:= \bigl\{(Y, B) : Y \in \cI(\cG),\; B \in \cK_{\cG}(Y)\bigr\}, \\
  \Omega_2(\cG) &:= \bigl\{(Z, B) : Z \notin \cI(\cG),\; \emptyset \neq B \subseteq T_{\cG}(Z)\bigr\}.
\end{align*}

- \textup{(Small-edge and constant-$1$ Question~7.1 $u$-MVT inequalities.)} Let $q > 0$ and $\rho \in (0, 1)$.

- If $r_0 = 1$, then $M_\rho(\cG) \ge \frac{-\ln(1 - \rho)}{q}\,\tau_q(\cG)$. For every $r_0 \ge 1$, every $K_{\mathrm{sr}} > \frac{1}{2}$, and every $\rho \ge K_{\mathrm{sr}}\,r_0\,q$,
\begin{equation}
  M_\rho(\cG) \;\ge\; \left(1 - \frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}}\right)\frac{-\ln(1 - \rho)}{q}\,\tau_q(\cG) \;=\; \frac{-\ln(1 - \rho)}{M(K_{\mathrm{sr}})\,q}\,\tau_q(\cG),
\end{equation}
where $M(K_{\mathrm{sr}}) := \bigl(1 - \frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}}\bigr)^{-1}$. In particular: $M(100) < 1.0326$ and $M(30) < 1.0928$; at $K_{\mathrm{sr}} = 5$, $\rho \ge 5\,r_0\,q$ implies $M_\rho(\cG) \ge \frac{2(-\ln(1 - \rho))}{3 q}\,\tau_q(\cG)$; and for every $\varepsilon \in (0, 1/3]$ and $K_{\mathrm{sr}} \ge \frac{2}{\varepsilon}\ln\frac{e}{\varepsilon}$, we have $1 - \frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}} \ge 1 - \varepsilon$.

- For $r_0 = 1$, $M_\rho(\cG) \ge \tau_\rho(\cG)$. For every $r_0 \ge 2$ and every $K > 0$,
\begin{equation}
  M_\rho(\cG) \;\ge\; \frac{(r_0 - 1)\,K}{(r_0 - 1) + K}\,e^{-\frac{r_0 - 1}{K}}\,\tau_{\rho / K}(\cG),
\end{equation}
with the exact refinements $M_\rho(\cG) \ge \bigl(K - \frac{1}{2}\ln(1 + 2K)\bigr)\tau_{\rho / K}(\cG)$ at $r_0 = 2$ and $M_\rho(\cG) \ge \bigl(K - \frac{1}{2}\ln(3K^2 + 3K + 1) + \frac{1}{\sqrt{3}}(\arctan(\sqrt{3}(2K + 1)) - \frac{\pi}{3})\bigr)\tau_{\rho / K}(\cG)$ at $r_0 = 3$. Consequently, $M_\rho(\cG) \ge \tau_{\rho / K_{\mathrm{sub}}(r_0)}(\cG)$ holds for all $r_0 \ge 1$ with $K_{\mathrm{sub}}(r_0)$ as in~(eq:Ksub-def).

**Proof.** 
To prove~(1), take $(Y, B) \in \Omega_1(\cG)$. Then $B \cap Y = \emptyset$ and $B = E_0 \setminus Y \neq \emptyset$ for some $E_0 \in \cG$, so $Z := Y \sqcup B \supseteq E_0$ lies outside $\cI(\cG)$ and $\tau_{\cG}(Z) \le |E_0| \le r_0$. Every $E \in \cG$ contained in $Z$ satisfies $\emptyset \neq E \setminus Y \subseteq B$, and minimality of $B \in \cK_{\cG}(Y)$ forces $E \setminus Y = B$, hence $B \subseteq E$; intersecting over all such $E$ gives $B \subseteq T_{\cG}(Z)$ and $(Z, B) \in \Omega_2(\cG)$.

Conversely, given $(Z, B) \in \Omega_2(\cG)$, put $Y := Z \setminus B$. No $E \in \cG$ satisfies $E \subseteq Y$, else $E \subseteq Z$ would force $B \subseteq T_{\cG}(Z) \subseteq E \subseteq Z \setminus B$, contradicting $B \neq \emptyset$; thus $Y \in \cI(\cG)$. Choosing any $E_0 \in \cG$ inside $Z$ yields $E_0 \setminus Y = B$, and any $E_1 \in \cG$ with $E_1 \setminus Y \subseteq B$ satisfies $E_1 \subseteq Z$, hence $B \subseteq T_{\cG}(Z) \subseteq E_1$ and $E_1 \setminus Y = B$, so $B \in \cK_{\cG}(Y)$ and $(Y, B) \in \Omega_1(\cG)$.

For~(2), if $\cG = \emptyset$ every bound is $0 \ge 0$. Assume $\cG \neq \emptyset$ and fix $t \in (0, 1)$. For each $Y \in \cI(\cG)$, $\cK_{\cG}(Y)$ covers $\cG$, so $\tau_q(\cG) \le \Ex_{\mu_t^{\cG}}[w_q(\cK_{\cG}(Y))]$, while $\{u\} \in \cK_{\cG}(Y)$ holds if and only if $u \in U_{\cG}(Y)$. Summing $\lambda_t^{|Y|}$ over $|B| = 1$ and $\lambda_t^{|Y|} q^{|B|}$ over $(Y, B) \in \Omega_1(\cG)$ via part~(1) (noting $\tau_{\cG}(Z) = 0$ contributes $0$ to both sums) gives
\begin{align*}
  Z_{\cG}(\lambda_t)\,B_t(\cG) &\;=\; \sum_{Z \notin \cI(\cG)} \tau_{\cG}(Z)\,\lambda_t^{|Z| - 1}, \\
  Z_{\cG}(\lambda_t)\,\Ex_{\mu_t^{\cG}}\bigl[w_q(\cK_{\cG}(Y))\bigr] &\;=\; \sum_{Z \notin \cI(\cG)} \lambda_t^{|Z|}\Bigl[\bigl(1 + q / \lambda_t\bigr)^{\tau_{\cG}(Z)} - 1\Bigr].
\end{align*}
For $x := q / \lambda_t > 0$, $r_0 \ge 2$, and every integer $1 \le \tau \le r_0$, monotonicity of the prefix average $\frac{1}{\tau}\sum_{j=0}^{\tau - 1}(1 + x)^j$ and term-by-term comparison give
\[
  \frac{(1 + x)^\tau - 1}{\tau x} \;\le\; \frac{(1 + x)^{r_0} - 1}{r_0 x} \;=\; \sum_{k=0}^{r_0 - 1} \frac{(r_0 - 1)\cdots(r_0 - k)}{(k + 1)!}\,x^k \;\le\; \frac{e^{(r_0 - 1)x} - 1}{(r_0 - 1)x}.
\]
Setting $t(u) := 1 - e^{-u}$ ($u > 0$, so $\lambda_{t(u)} = e^u - 1 > u$) and $a := (r_0 - 1)q$, Lemma~(lem:hardcore)(2) yields $h_{\cG}'(u) \ge \tau_q(\cG)/q$ when $r_0 = 1$, and for all $r_0 \ge 2$ and $u > 0$,
\begin{equation}
  h_{\cG}'(u) \;\ge\; \frac{r_0\,u^{r_0 - 1}}{(u + q)^{r_0} - u^{r_0}}\,\tau_q(\cG) \;\ge\; \frac{a / u}{e^{a / u} - 1}\,\frac{\tau_q(\cG)}{q}.
\end{equation}

To prove~(2)(i), set $u_2 := -\ln(1 - \rho) > \rho$. When $r_0 = 1$, the 1D Mean Value Theorem on $[0, u_2]$ gives $M_\rho(\cG) = h_{\cG}(u_2) \ge \frac{u_2}{q}\tau_q(\cG)$. Assume $r_0 \ge 2$ and $\rho \ge K_{\mathrm{sr}} r_0 q$ with $K_{\mathrm{sr}} > \frac{1}{2}$. For every $w > 0$, comparing power series gives $e^w - 1 - w = \sum_{k=2}^\infty \frac{w^k}{k!} < \frac{w}{2}\sum_{m=1}^\infty \frac{w^m}{m!} = \frac{w}{2}(e^w - 1)$, whence $\frac{w}{e^w - 1} > 1 - \frac{w}{2}$.

Put $u_1 := \frac{a}{2} = \frac{r_0 - 1}{2} q < \frac{u_2}{2 K_{\mathrm{sr}}} < u_2$ and $G(u) := u - u_1 \ln u$ on $[u_1, u_2]$. By~(eq:h-ode), $h_{\cG}'(u) \ge \frac{\tau_q(\cG)}{q}(1 - \frac{a}{2 u}) = \frac{\tau_q(\cG)}{q} G'(u)$ on $(u_1, u_2)$; since $h_{\cG}(u_1) \ge 0$, the 1D Mean Value Theorem on $h_{\cG} - \frac{\tau_q(\cG)}{q} G$ over $[u_1, u_2]$ gives
\[
  M_\rho(\cG) \;\ge\; \left(1 - \frac{1 + \ln(u_2 / u_1)}{u_2 / u_1}\right)\frac{u_2}{q}\,\tau_q(\cG) \;\ge\; \left(1 - \frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}}\right)\frac{u_2}{q}\,\tau_q(\cG),
\]
because $y \mapsto \frac{1 + \ln y}{y}$ is decreasing on $(1, \infty)$, proving~(eq:small-edge-halved). Numerical evaluation gives $M(100) < 1.0326$, $M(30) < 1.0928$, and $1 - \frac{1 + \ln 10}{10} > 0.6697 > \frac{2}{3}$. For $\varepsilon \in (0, 1/3]$, putting $x_0 := \frac{4}{\varepsilon}\ln\frac{e}{\varepsilon} \ge 12\ln(3e)$ yields $1 + \ln x_0 = \ln 4 + \ln(e/\varepsilon) + \ln\ln(e/\varepsilon) < 4\ln(e/\varepsilon)$, so $2 K_{\mathrm{sr}} \ge x_0$ gives $\frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}} \le \frac{1 + \ln x_0}{x_0} < \varepsilon$.

To prove~(2)(ii), $r_0 = 1$ is~(2)(i) at $q = \rho$. For $r_0 \ge 2$ and $q := \rho / K$, put $a := (r_0 - 1)q > 0$ and define $f_0(u) := \frac{a u}{a + u} e^{-a / u}$ for $u > 0$ with $f_0(0) := 0$. Then $f_0$ is continuous and strictly increasing on $[0, \infty)$ with
\[
  f_0'(u) \;=\; \frac{a}{u}\left(1 - \frac{u^2}{(a + u)^2}\right)e^{-a/u} \;<\; \frac{a}{u}\,e^{-a/u} \;<\; \frac{a / u}{e^{a / u} - 1}
\]
on $(0, u_2)$. Applying the 1D Mean Value Theorem to $h_{\cG} - \frac{\tau_q(\cG)}{q} f_0$ on $[0, u_2]$ using~(eq:h-ode) and $u_2 > \rho = K q$ gives $M_\rho(\cG) \ge \frac{\tau_q(\cG)}{q} f_0(K q)$, proving~(eq:small-edge-pade).

At $r_0 = 2$ and $r_0 = 3$, applying the 1D Mean Value Theorem to~(eq:h-ode) with the exact antiderivatives $f_2(u) := u - \frac{q}{2}\ln(1 + \frac{2u}{q})$ (which satisfies $f_2'(u) = \frac{2u}{2u + q}$) and
\[
  f_3(u) \;:=\; q\left[v - \frac{1}{2}\ln(3v^2 + 3v + 1) + \frac{1}{\sqrt{3}}\left(\arctan\bigl(\sqrt{3}(2v + 1)\bigr) - \frac{\pi}{3}\right)\right]
\]
(where $v := u / q$ and $f_3'(u) = \frac{3v^2}{3v^2 + 3v + 1}$) gives $K_{\mathrm{sub}}(2) = 1.753$ and $K_{\mathrm{sub}}(3) = 2.362$. For every $r_0 \ge 4$, $m := r_0 - 1 \ge 3 > \ln(3e)$ satisfies $z := \ln\bigl(\frac{m}{\ln(e m)}\bigr) > 0$, and $K := m / z$ obeys $(z + 1) e^z = m\bigl(1 - \frac{\ln\ln(e m)}{\ln(e m)}\bigr) < m$, so $\frac{m K}{m + K} e^{-m/K} = \frac{m}{(z + 1)e^z} > 1$. For $4 \le r_0 \le 10$ (noting $m/z < \frac{3 r_0}{\ln(e r_0)}$ for all $r_0 \ge 11$), direct evaluation at $K = \frac{3 r_0}{\ln(e r_0)}$ gives $\frac{m K}{m + K} e^{-m / K} > 1.034 > 1$.

Our finite-tree recursion in Section~(sec:backward) produces an exponentially tiny additive residual that cannot be absorbed into $q B_{\rho_0}(\cF)$ when $M_{\rho_0}(\cF)$ is near zero---for instance, on a single $r_0$-edge $\{E_0\}$, $q B_{\rho_0}(\{E_0\}) \asymp r_0 q \rho_0^{r_0 - 1} \to 0$ as $\rho_0 \to 0$. The next lemma handles arbitrary small $M_{\rho_0}(\cF)$ via a single-log Park--Pham sprinkle bound using Lemma~(lem:small-edge)(1) directly across all $L \ge \frac{150}{\eta_m}\ln(e r)$ without any extra cutoff on $L$; its Part~(1) also yields the componentwise small-$M_p$ single-log bound of Corollary~(cor:spread-cs71)(ii).

**Lemma (Single-log Park--Pham sprinkle bound).** 
Let $\cF \subseteq 2^V \setminus \{\emptyset\}$ be an $r$-bounded hypergraph on a finite set $V$ ($r \ge 1$), let $q > 0$ and $\rho_0, \eta_m \in (0, 1)$, and assume $L := \rho_0 / q \ge \frac{150}{\eta_m}\ln(e r)$.

- For every $M_{\rho_0}(\cF) \ge 0$,
\begin{equation}
  \tau_q(\cF) \;\le\; \left(\frac{1}{1 - \eta_m} + \frac{65}{\eta_m^2 L}\right)\frac{q}{\rho_0}\bigl(e^{M_{\rho_0}(\cF)} - 1\bigr).
\end{equation}

- If moreover $\rho_0 \in (0, 2/3]$ and $M_{\rho_0}(\cF) \le \delta_M$ for some $\delta_M > 0$, then
\begin{equation}
  \tau_q(\cF) \;\le\; \left[\frac{1 + \eta_m\ln 3}{1 - \eta_m}\cdot\frac{e^{\delta_M} - 1}{\delta_M} + \frac{110\,e^{\delta_M}}{\eta_m\,L}\right]\frac{q}{-\ln(1 - \rho_0)}\,M_{\rho_0}(\cF).
\end{equation}

**Proof.** 
If $\cF = \emptyset$, both bounds vanish; assume $\cF \neq \emptyset$. Set $\ell_0 := r$, $\ell_i := \lfloor \ell_{i-1} / 2 \rfloor$ for $i \ge 1$, and $m := \lfloor \log_2 r \rfloor + 1 \ge 1$ (so $\ell_{m-1} = 1$ and $\ell_m = 0$). If $m = 1$, set $\rho_1 := \rho_0$; if $m \ge 2$, we reserve $\rho_m := (1 - \eta_m)\rho_0$ for the final singleton round and split the remaining budget $\eta_m\rho_0$ via the hybrid schedule
\[
  \rho_{m - k} \;:=\; \eta_m\,\rho_0\left(\frac{3}{4\,k(k + 1)} + \frac{1}{4\,m}\right) \qquad (1 \le k \le m - 1).
\]
This hybrid weighting avoids the $(\ln r)^2$ blowup that uniform weights $\frac{\eta_m\rho_0}{m}$ would suffer at $k = 1$ (where $\ell_{m-2} \le 3$ decays only quadratically in $q / \rho_{m - 1}$), while its $\frac{1}{4m}$ floor ensures $4 q / \rho_{m - k} < 1$ at large $k$ where $\ell_{m - k} \ge 2^{k - 1}$ produces doubly exponential decay. Telescoping $\sum_{k=1}^{m-1} \frac{1}{k(k + 1)} = 1 - \frac{1}{m}$ yields $\sum_{i=1}^{m-1} \rho_i = \eta_m\rho_0(1 - \frac{1}{m}) < \eta_m\rho_0$ and $\sum_{i=1}^m \rho_i \le \rho_0$. Sample independent $W_i \sim \pi_{\rho_i}^V$ ($1 \le i \le m$) and put $W_{\le i} := \bigcup_{j=1}^i W_j$ ($W_{\le 0} := \emptyset$), so $W_{\le i} \sim \pi_{\tilde{\rho}_i}^V$ with $\tilde{\rho}_m \le \rho_0$ and $\tilde{\rho}_i < \eta_m\rho_0$ ($1 \le i < m$).

Monotone coupling gives $\Prb(W_{\le m} \in \cI(\cF)) \ge e^{-M_{\rho_0}(\cF)}$ and $\Prb(W_{\le i} \notin \cI(\cF)) \le 1 - e^{-M_{\rho_0}(\cF)}$ for all $1 \le i \le m$. Furthermore, convexity of $-\ln(1 - x)$ gives $-\ln(1 - \eta_m\rho_0) \le \eta_m(-\ln(1 - \rho_0))$, so Lemma~(lem:hardcore)(3) yields $\Prb(W_{\le i} \notin \cI(\cF)) \le M_{\tilde{\rho}_i}(\cF) \le \eta_m M_{\rho_0}(\cF)$ for all $1 \le i < m$.

Initialize $\cH_0 := \cF$, and for $i = 1, \dots, m$: if $\cH_{i-1} = \emptyset$ or $W_i \notin \cI(\cH_{i-1})$, put $\cU_i := \cH_i := \emptyset$; otherwise set $\cK_i := \cK_{\cH_{i-1}}(W_i)$, $\cU_i := \{B \in \cK_i : |B| > \ell_i\}$, and $\cH_i := \{B \in \cK_i : |B| \le \ell_i\}$. By induction, every $H \in \cH_i$ has $|H| \le \ell_i$ and satisfies $H \cup W_{\le i} \supseteq E$ for some $E \in \cF$, so $W_i \notin \cI(\cH_{i-1})$ implies $W_{\le i} \notin \cI(\cF)$.

On the event $\{W_{\le m} \in \cI(\cF)\}$ we have $\cH_m = \emptyset$ (as $\ell_m = 0$), so $\bigcup_{i=1}^m \cU_i$ covers $\cF$ and $\tau_q(\cF)\,e^{-M_{\rho_0}(\cF)} \le \sum_{i=1}^m \Ex[w_q(\cU_i)]$. Conditioning on $W_{\le i - 1}$ and applying Lemma~(lem:small-edge)(1) to $\cH_{i-1}$ ($\tau_{\cH_{i-1}}(Z) \le \ell_{i-1}$) with $\pi_{\rho_i}^V(W_i) = \bigl(\frac{1 - \rho_i}{\rho_i}\bigr)^{|B|} \pi_{\rho_i}^V(Z)$ ($Z = W_i \sqcup B$) yields
\[
  \Ex\bigl[w_q(\cU_i)\bigr] \;\le\; S_i\,\Prb\bigl(W_{\le i} \notin \cI(\cF)\bigr),
  \qquad
  S_i \;:=\; \sum_{t = \ell_i + 1}^{\ell_{i - 1}} \binom{\ell_{i - 1}}{t}\left(\frac{q(1 - \rho_i)}{\rho_i}\right)^t.
\]

Always $S_m = \frac{q(1 - \rho_m)}{\rho_m} < \frac{1}{1 - \eta_m}\frac{q}{\rho_0}$. When $\rho_0 \le 2/3$, using $\frac{1 - \rho_0}{\rho_0}(-\ln(1 - \rho_0)) \le 1$, $-\ln(1 - \rho_0) \le \ln 3$, and $\frac{-\ln(1 - \rho_0)}{\rho_0} \le \frac{3\ln 3}{2}$, we get $S_m(-\ln(1 - \rho_0)) = \frac{1 - (1 - \eta_m)\rho_0}{(1 - \eta_m)\rho_0}(-\ln(1 - \rho_0))\,q \le \frac{1 + \eta_m\ln 3}{1 - \eta_m}\,q$ (which closes $m = 1$ directly).

For $m \ge 2$, $\ln(e r) \ge 1 + (m - 1)\ln 2 > m\ln 2$ implies $\eta_m L \ge 150\ln(2e) > 253.97$ and $\frac{\eta_m L}{m} > 150\ln 2 > 103.972$. Thus every $1 \le k \le m - 1$ satisfies $x_k := \frac{q}{\rho_{m - k}} < \min\bigl(\frac{4 k(k + 1)}{3\,\eta_m L},\, \frac{4 m}{\eta_m L}\bigr)$ and $4 x_k < \frac{16}{150\ln 2} < 0.1539$. For $k = 1$ ($\ell_{m-2} \le 3$, $x_1 < 0.01051$), $S_{m-1} \le 3 x_1^2 + x_1^3 < \frac{21.41}{(\eta_m L)^2}$. For $2 \le k \le m - 1$ ($\ell_{m - k} \ge 2^{k - 1}$ and $\sum_{t = \ell + 1}^{2\ell + 1} \binom{2\ell + 1}{t} = 4^\ell$), we obtain
\[
  S_{m - k} \;\le\; x_k(4 x_k)^{\ell_{m - k}} \;\le\; \frac{64\,k^2(k + 1)^2}{9\,(\eta_m L)^2}\,(0.1539)^{2^{k - 1} - 1},
\]
whose sum over $k \ge 2$ is at most $(39.40 + 3.74 + 0.006)/(\eta_m L)^2$, giving $\sum_{i=1}^{m-1} S_i < \frac{64.56}{(\eta_m L)^2} = \frac{64.56}{\eta_m^2 L}\frac{q}{\rho_0}$. Dividing by $e^{-M_{\rho_0}(\cF)}$ proves~(eq:pp-part1). For~(eq:pp-part2), combine the $S_m$ bound with $\Prb(W_{\le i} \notin \cI(\cF)) \le \eta_m M_{\rho_0}(\cF)$ ($i < m$), $64.56 \cdot \frac{3\ln 3}{2} < 107 < 110$, $e^{-M_{\rho_0}(\cF)} \ge e^{-\delta_M}$, and $e^{M_{\rho_0}(\cF)} - 1 \le \frac{e^{\delta_M} - 1}{\delta_M} M_{\rho_0}(\cF)$.

We now turn to $\gamma$-thinning. Although the singleton term $\Ex_{\nu_\gamma}[|S_{\cH}(A)|]$ cancels identically in both $D$ and $\tD$ from the thinning entropy identity and blocked-vertex additivity, working with the *unnormalized* slack $D(\cH, \rho)$ lets $-\ln(1 - \rho') - \ln(1 - \gamma\rho) = -\ln(1 - \rho)$ combine $(-\ln(1 - \rho')) B_\rho(\cH)$ with the KL bound $\DKL(\nu_\gamma \,\|\, \pi_{\gamma\rho}^V) \le (-\ln(1 - \gamma\rho)) B_\rho(\cH)$ directly into $(-\ln(1 - \rho)) B_\rho(\cH)$ with zero drift; by contrast, the normalized slack $\tD$ divides by $-\ln(1 - \rho')$ and incurs multiplicative drift $\frac{-\ln(1 - \rho)}{-\ln(1 - \rho')} = 1 + \frac{-\ln(1 - \gamma\rho)}{-\ln(1 - \rho')}$ (an additive penalty of $\frac{-\ln(1 - \gamma\rho)}{-\ln(1 - \rho')}\tD \sim \frac{\gamma}{1 - \gamma}\tD$ at small $\rho$). Simultaneously, we record shrinking-map monotonicity so that degree, edge-count, and connected-component invariants survive every contraction and outer-tree transition.

**Lemma ($\gamma$-thinning coupling, shrinking-map invariance, and zero-drift inequality).** 
Let $\cH \subseteq 2^V \setminus \{\emptyset\}$ be an antichain on a finite set $V$, let $\rho, \gamma \in (0, 1)$, and set $\rho' := \frac{(1 - \gamma)\rho}{1 - \gamma\rho} \in (0, \rho)$. Couple $Y \sim \mu_\rho^{\cH}$ with the random thinned subset $A_{\mathrm{draw}} := Y \cap \xi$ for $\xi \sim \pi_\gamma^V$ independent of $Y$, and denote by $\nu_\gamma$ the marginal distribution of $A_{\mathrm{draw}}$ on $\cI(\cH)$. For each deterministic $A \in \cI(\cH)$, set $S_{\cH}(A) := U_{\cH}(A)$, $V_A := V \setminus (A \sqcup S_{\cH}(A))$, and $\cH_A := \{F \in \Min\{E \setminus A : E \in \cH\} : |F| \ge 2\}$. Then:

- Every $F \in \cH_A$ satisfies $F \subseteq V_A$ ($\cH_A$ is an antichain on $V_A$ with $\emptyset \notin \cH_A$), conditional on $A$ the remainder $R := Y \setminus A$ has law $\mu_{\rho'}^{\cH_A}$ on $V_A$, $U_{\cH}(Y) = S_{\cH}(A) \sqcup U_{\cH_A}(R)$ pathwise, and $B_\rho(\cH) = \Ex_{A \sim \nu_\gamma}\bigl[|S_{\cH}(A)| + B_{\rho'}(\cH_A)\bigr]$.

Moreover, for any finite set families $\cA, \cB \subseteq 2^V \setminus \{\emptyset\}$ with $\cB \subseteq \{\psi(E) : E \in \cA\}$ under a partial map $\psi : \cA \rightharpoonup 2^V$ satisfying $\psi(E) \subseteq E$, we have $|\cB| \le |\cA|$, $\Delta(\cB) \le \Delta(\cA)$, $N_{\mathrm{cc}}(\cB) \le N_{\mathrm{cc}}(\cA)$, and $M_{\mathrm{cc}}(\cB) \le M_{\mathrm{cc}}(\cA)$ (in particular, $|\cH_A| \le |\cH|$ and $\Delta(\cH_A) \le \Delta(\cH)$).

- \textup{(Zero-drift exact thinning inequality.)} $\Ex_{A \sim \nu_\gamma}\bigl[D(\cH_A, \rho')\bigr] \le D(\cH, \rho)$.

**Proof.** 
For~(1), fix $A \in \cI(\cH)$. Since no $E \in \cH$ lies in $A$, $\emptyset \notin \Min\{E \setminus A : E \in \cH\}$. Its size-$1$ elements are precisely $\{\{u\} : u \in S_{\cH}(A)\}$, so every minimal element $F$ of size at least $2$ is disjoint from $S_{\cH}(A)$ and hence contained in $V_A$. For any $R \subseteq V \setminus A$, we have $A \sqcup R \in \cI(\cH)$ if and only if $R \subseteq V_A$ and $R \in \cI(\cH_A)$, in which case
\begin{equation}
  \Prb(Y = A \sqcup R,\; A_{\mathrm{draw}} = A) \;=\; \frac{(\gamma\lambda_\rho)^{|A|}\bigl((1 - \gamma)\lambda_\rho\bigr)^{|R|}}{Z_{\cH}(\lambda_\rho)},
\end{equation}
where $(1 - \gamma)\lambda_\rho = \lambda_{\rho'}$ and $1 - \rho = (1 - \gamma\rho)(1 - \rho')$. Thus $(Y \setminus A \mid A) \sim \mu_{\rho'}^{\cH_A}$ on $V_A$.

For $Y = A \sqcup R$ with $R \in \cI(\cH_A)$, the partition $V \setminus Y = S_{\cH}(A) \sqcup (V_A \setminus R)$ gives $U_{\cH}(Y) = S_{\cH}(A) \sqcup U_{\cH_A}(R)$ pathwise, and taking expectations yields $B_\rho(\cH) = \Ex_{\nu_\gamma}[|S_{\cH}(A)| + B_{\rho'}(\cH_A)]$.

For the shrinking-map claim, pick for each $F \in \cB$ one witness $E_F \in \cA$ with $\psi(E_F) = F \subseteq E_F$. Because $\psi$ is single-valued, $F \mapsto E_F$ is injective, maps $\{F \in \cB : v \in F\}$ injectively into $\{E \in \cA : v \in E\}$ for each $v \in V$, and sends any intersecting pair $F_1, F_2 \in \cB$ to $E_{F_1} \cap E_{F_2} \supseteq F_1 \cap F_2 \neq \emptyset$ in the same $2$-section connected component of $\cA$. Hence every component $\cB_\beta$ of $\cB$ maps injectively into one component $\cA_\alpha$ of $\cA$ with $\bigcup_{F \in \cB_\beta} F \subseteq \bigcup_{E \in \cA_\alpha} E$, establishing all four monotonicity bounds.

For~(2), summing~(eq:thin-joint) over $R \in \cI(\cH_A)$ gives
\[
  \nu_\gamma(A) \;=\; \pi_{\gamma\rho}^V(A)\,\exp\!\Bigl(M_\rho(\cH) - M_{\rho'}(\cH_A) + \ln(1 - \rho')\,|S_{\cH}(A)|\Bigr),
\]
so taking $\Ex_{A \sim \nu_\gamma}[\ln(\nu_\gamma(A)/\pi_{\gamma\rho}^V(A))]$ yields
\begin{equation}
  M_\rho(\cH) \;=\; \DKL\bigl(\nu_\gamma \,\big\|\, \pi_{\gamma\rho}^V\bigr) + \Ex_{\nu_\gamma}\bigl[M_{\rho'}(\cH_A)\bigr] - \ln(1 - \rho')\,\Ex_{\nu_\gamma}\bigl[|S_{\cH}(A)|\bigr].
\end{equation}
Enumerating $V = \{v_1, \dots, v_n\}$, the independence of $\ind_{v_k \in \xi} \sim \mathrm{Ber}(\gamma)$ from $(Y, \xi_{<k})$ together with Lemma~(lem:hardcore)(3) gives
\[
  \Prb\bigl(v_k \in A_{\mathrm{draw}} \mid Y_{<k},\, \xi_{<k}\bigr) \;=\; \gamma\,\Prb_{\mu_\rho^{\cH}}\bigl(v_k \in Y \mid Y_{<k}\bigr) \;\in\; [0, \gamma\rho].
\]

Averaging conditional on $A_{\mathrm{draw}} \cap V_{<k}$ yields $\Prb_{\nu_\gamma}(v_k \in A_{\mathrm{draw}} \mid A_{\mathrm{draw}} \cap V_{<k}) \in [0, \gamma\rho]$ with mean $\gamma p_{\{v_k\}}^{\cH, \rho}$, so the relative-entropy chain rule and convexity of $\dKL(\cdot \,\|\, \gamma\rho)$ on $[0, \gamma\rho]$ give the KL bound $\DKL(\nu_\gamma \,\|\, \pi_{\gamma\rho}^V) \le (-\ln(1 - \gamma\rho)) B_\rho(\cH)$. Substituting~(eq:thin-kl-id) and $\Ex_{\nu_\gamma}[B_{\rho'}(\cH_A)] + \Ex_{\nu_\gamma}[|S_{\cH}(A)|] = B_\rho(\cH)$ into $\Ex_{\nu_\gamma}[D(\cH_A, \rho')]$ cancels $\Ex_{\nu_\gamma}[|S_{\cH}(A)|]$ identically, and applying the KL bound together with $-\ln(1 - \rho') - \ln(1 - \gamma\rho) = -\ln(1 - \rho)$ then yields
\begin{align*}
  \Ex_{\nu_\gamma}\bigl[D(\cH_A, \rho')\bigr]
  &\;=\; \bigl(-\ln(1 - \rho')\bigr)\,B_\rho(\cH) - M_\rho(\cH) + \DKL\bigl(\nu_\gamma \,\big\|\, \pi_{\gamma\rho}^V\bigr) \\
  &\;\le\; \bigl(-\ln(1 - \rho)\bigr)\,B_\rho(\cH) - M_\rho(\cH) \;=\; D(\cH, \rho). \qedhere
\end{align*}

## Local-Degree Unified Cliff Switching and Two-Rule Outer-Tree Contraction

Fix a finite set $V$ with a total order $<$, and fix antichains $\cG_{\mathrm{rem}} \subseteq \cH \subseteq 2^V \setminus \{\emptyset\}$ with $\rank(\cG_{\mathrm{rem}}) \le k_i$. We keep the ambient filtered hypergraph $\cH$ decoupled from the target edge family $\cG_{\mathrm{rem}}$ being contracted, because resetting $\cH \leftarrow \cG_{\mathrm{rem}}$ can inflate $B_\rho$ without increasing $M_\rho$ (as illustrated before Proposition~(prop:backward-tree)). Let $1 \le k_{i+1} < k_i$ be integers, let $\rho, \gamma, c \in (0, 1)$, set $\rho' := \frac{(1 - \gamma)\rho}{1 - \gamma\rho}$, and let $q = \rho / L > 0$. Under Lemma~(lem:thinning)'s notation, for each $A \in \cI(\cH)$ define
\begin{align*}
  \cG_{\mathrm{rem}, A}^* &:= \Min\bigl\{E \setminus A : E \in \cG_{\mathrm{rem}},\; (E \setminus A) \cap S_{\cH}(A) = \emptyset\bigr\}, \\
  \cK_A^* &:= \bigl\{F \in \cH_A : \exists G \in \cG_{\mathrm{rem}, A}^*,\; F \subseteq G\bigr\},
  \qquad
  \cF_{\mathrm{top}}(A) := \bigl\{F \in \cK_A^* : |F| > k_{i+1}\bigr\},
\end{align*}
so that every $F \in \cF_{\mathrm{top}}(A)$ satisfies $k_{i+1} + 1 \le |F| \le k_i$. To force every surviving top edge to have uniformly small marginals on all large proper subsets (Lemma~(lem:uniform-bad)), we collect into a single cover family every subset $I \subseteq F$ ($|I| > k_{i+1}$) whose hard-core marginal drops below $(c\rho')^{|I|}$ across at least one single-vertex step $I \setminus \{v\} \to I$:
\begin{equation}
\begin{aligned}
  \cC_{\mathrm{cliff}}(A) \;:=\; \Bigl\{I \subseteq V_A : |I| > k_{i+1},\;\; &\bigl(\exists F \in \cF_{\mathrm{top}}(A),\, I \subseteq F\bigr), \\
  &p_I^{\cH_A, \rho'} < (c\rho')^{|I|},\;\; \exists v \in I,\, p_{I \setminus \{v\}}^{\cH_A, \rho'} \ge (c\rho')^{|I| - 1}\Bigr\}.
\end{aligned}
\end{equation}
Because every $F \in \cF_{\mathrm{top}}(A) \subseteq \cH_A$ automatically obeys $p_F^{\cH_A, \rho'} = 0 < (c\rho')^{|F|}$, the single family $\cC_{\mathrm{cliff}}(A)$ simultaneously absorbs both full edges $I = F \in \cF_{\mathrm{top}}(A)$ having a high-marginal codimension-$1$ subset $F \setminus \{v\}$ and proper-subset cliffs ($I \subsetneq F$), with $k_{i+1} + 1 \le |I| \le k_i$.

When switching a cliff pair $(A, I)$ ($A \in \cI(\cH)$, $I \in \cC_{\mathrm{cliff}}(A)$, $|I| = k_i - j$) by moving all but one vertex $v \in I$ into $A$ and recording the parent residual $E' \setminus I$ of a canonical parent $E' \in \cG_{\mathrm{rem}}$ (of size at most $j$), a global count on the residual $E' \setminus I \subseteq V$ yields $\binom{|V|}{\le j}$, which is essentially sharp in general: for any $1 \le j \le k_i - k_{i+1} - 1$ and $r \ge k_i$, partitioning $V = E_{\mathrm{big}} \sqcup R$ with $|E_{\mathrm{big}}| = r$ and $|R| = |V| - r$, choosing an injection $T \mapsto F(T) \in \binom{E_{\mathrm{big}}}{k_i - j}$ on $\binom{R}{j}$ (whenever $\binom{|V| - r}{j} \le \binom{r}{k_i - j}$), and setting $\cG_{\mathrm{rem}} := \{F(T) \sqcup T : T \in \binom{R}{j}\}$ and $\cH := \{E_{\mathrm{big}}\} \cup \cG_{\mathrm{rem}}$ produces antichains $\cG_{\mathrm{rem}} \subseteq \cH$ with $\binom{|V| - r}{j}$ pairs $(A, I) = (E_{\mathrm{big}} \setminus F(T),\, F(T))$ having $F(T) \in \cF_{\mathrm{top}}(A)$ and sharing the same union $A \sqcup I = E_{\mathrm{big}}$. Observing that the canonical parent $E' \in \cG_{\mathrm{rem}}$ must contain the dropped vertex $v$ and that its residual $E' \setminus I$ lies in $E' \setminus \{v\}$ with size at most $j$ simultaneously caps the same switching fiber by $\Delta(\cG_{\mathrm{rem}})\binom{k_i - 1}{\le j}$, unlocking both our bounded-degree single-log regime and our local-degree $X_{\mathrm{cc}}$ regime.

**Lemma (Global subset-uniqueness and local-degree unified cliff switching).** 
For every $0 \le j \le k_i - k_{i+1} - 1$, writing $\cC_{\mathrm{cliff}}^{(k_i - j)}(A) := \{I \in \cC_{\mathrm{cliff}}(A) : |I| = k_i - j\}$, we have
\begin{equation}
\begin{aligned}
  \Ex_{A \sim \nu_\gamma}\Bigl[w_q\bigl(\cC_{\mathrm{cliff}}^{(k_i - j)}(A)\bigr)\Bigr]
  \;\le\; \frac{1}{1 - c}\,\min\!\left(\binom{|V|}{\le j},\;\; \Delta(\cG_{\mathrm{rem}})\,\binom{k_i - 1}{\le j}\right)& \\
  \times \left(\frac{1 - \gamma\rho}{c\gamma L}\right)^{k_i - j - 1} q\,B_\rho(\cH).&
\end{aligned}
\end{equation}
For the full-edge subfamily $\cF_{\mathrm{top}}^{(k_i - j)}(A) \cap \cC_{\mathrm{cliff}}^{(k_i - j)}(A)$ ($I = F \in \cH_A$), the prefactor $\frac{1}{1 - c}$ drops to $1$.

**Proof.** 
Fix $m := k_i - j \in \{k_{i+1} + 1, \dots, k_i\}$. We first establish global $(Z_I, T_{\mathrm{diff}})$ subset-uniqueness. Consider all pairs $(A, I)$ with $A \in \cI(\cH)$, $|I| = m$, and $I \subseteq F$ for at least one $F \in \cF_{\mathrm{top}}(A)$. Endow $2^V$ with size-then-$<$-lexicographic order, and choose canonically the first $F \in \cF_{\mathrm{top}}(A)$ with $I \subseteq F$, the first $G \in \cG_{\mathrm{rem}, A}^*$ with $F \subseteq G$, and the first $E' \in \cG_{\mathrm{rem}}$ with $E' \setminus A = G$. Since $I \subseteq F \subseteq G = E' \setminus A$, we have $I \cap A = \emptyset$ and $I \subseteq E'$, so $Z_I := A \sqcup I$ and $T_{\mathrm{diff}} := E' \setminus I$ satisfy $E' = I \sqcup T_{\mathrm{diff}}$, $I \cap T_{\mathrm{diff}} = \emptyset$, and $|T_{\mathrm{diff}}| = |E'| - m \le k_i - m = j$.

Suppose $(A_1, I_1)$ and $(A_2, I_2)$ (with canonical parents $E'_1, E'_2 \in \cG_{\mathrm{rem}}$) satisfy $A_1 \sqcup I_1 = A_2 \sqcup I_2 = Z_I$ and $E'_1 \setminus I_1 = E'_2 \setminus I_2 = T_{\mathrm{diff}}$. Then $I_2 \setminus A_1 \subseteq (A_2 \sqcup I_2) \setminus A_1 = I_1$, and since $I_1 \cap A_1 = \emptyset$,
\[
  E'_2 \setminus A_1 \;=\; (I_2 \sqcup T_{\mathrm{diff}}) \setminus A_1 \;=\; (I_2 \setminus A_1) \cup (T_{\mathrm{diff}} \setminus A_1) \;\subseteq\; I_1 \cup (T_{\mathrm{diff}} \setminus A_1) \;=\; E'_1 \setminus A_1.
\]
Because $E'_1 \setminus A_1 \in \cG_{\mathrm{rem}, A_1}^*$ is disjoint from $S_{\cH}(A_1)$, its subset $E'_2 \setminus A_1$ is also disjoint from $S_{\cH}(A_1)$; minimality of $E'_1 \setminus A_1$ in $\cG_{\mathrm{rem}, A_1}^*$ forces $E'_2 \setminus A_1 = E'_1 \setminus A_1$. Hence $I_1 \subseteq E'_1 \setminus A_1 = (I_2 \setminus A_1) \cup (T_{\mathrm{diff}} \setminus A_1)$ together with $I_1 \cap T_{\mathrm{diff}} = \emptyset$ implies $I_1 \subseteq I_2$. By symmetry $I_2 \subseteq I_1$, so $I_1 = I_2$ and $A_1 = Z_I \setminus I_1 = A_2$.

We now perform the switching. Fix $I \in \cC_{\mathrm{cliff}}^{(m)}(A)$, let $v \in I$ be the $<$-least vertex such that $J := I \setminus \{v\}$ satisfies $p_J^{\cH_A, \rho'} \ge (c\rho')^{m - 1}$, and pick $F \in \cF_{\mathrm{top}}(A) \subseteq \cH_A$ with $I \subseteq F$. Since $J \subsetneq I \subseteq F$ strictly and $\cH_A$ is an antichain, $J \in \cI(\cH_A)$ unconditionally, so $A^* := A \sqcup J \in \cI(\cH)$ and $v \in V_A \setminus J$.

Conditioning $R \sim \mu_{\rho'}^{\cH_A}$ on $\{J \subseteq R\}$ gives the hard-core measure at density $\rho'$ on $V_A \setminus J$ for $\cH' := \Min\{F' \setminus J : F' \in \cH_A\} \subseteq 2^{V_A \setminus J} \setminus \{\emptyset\}$, which satisfies $v \in U_{\cH_A}(R)$ if and only if $v \in U_{\cH'}(R \setminus J)$, with $p_{\{v\}}^{\cH', \rho'} = p_I^{\cH_A, \rho'} / p_J^{\cH_A, \rho'}$. By Lemma~(lem:hardcore)(1) on $(\cH', V_A \setminus J)$ at $v$,
\[
  \Prb_{R \sim \mu_{\rho'}^{\cH_A}}\bigl(v \in U_{\cH_A}(R) \mid J \subseteq R\bigr) \;=\; 1 - \frac{p_I^{\cH_A, \rho'}}{\rho'\,p_J^{\cH_A, \rho'}} \;>\; 1 - c,
\]
and this probability equals $1$ when $I = F \in \cH_A$ (since $p_F^{\cH_A, \rho'} = 0$).

Under Lemma~(lem:thinning)'s coupling $(Y, A_{\mathrm{draw}})$, for $Y = A \sqcup R$ with $R \supseteq J$ we have $v \in U_{\cH_A}(R)$ if and only if $v \in U_{\cH}(Y)$, and for every $Y^* \in \cI(\cH)$ with $A^* \subseteq Y^*$, $\Prb(Y = Y^*,\, A_{\mathrm{draw}} = A) = \bigl(\frac{1 - \gamma}{\gamma}\bigr)^{m - 1}\Prb(Y = Y^*,\, A_{\mathrm{draw}} = A^*)$. Using $\frac{1 - \gamma}{\gamma\rho'} = \frac{1 - \gamma\rho}{\gamma\rho}$ and $q^m = q(\rho / L)^{m - 1}$ yields
\[
  \nu_\gamma(A)\,q^m \;\le\; C_{\mathrm{pre}}\left(\frac{1 - \gamma\rho}{c\gamma L}\right)^{m - 1} q \sum_{\substack{Y^* \in \cI(\cH) \\ A^* \subseteq Y^*,\, v \in U_{\cH}(Y^*)}} \Prb\bigl(Y = Y^*,\, A_{\mathrm{draw}} = A^*\bigr),
\]
where $C_{\mathrm{pre}} := \frac{1}{1 - c}$ (or $1$ for $I = F$). Because $Z_I = A^* \sqcup \{v\}$, subset-uniqueness makes $(A, I) \mapsto (A^*, v, T_{\mathrm{diff}})$ globally injective. For any fixed $(A^*, v)$, every preimage $(A, I)$ has canonical parent $E' \in \{E \in \cG_{\mathrm{rem}} : v \in E\}$ (at most $\Delta(\cG_{\mathrm{rem}})$ choices) and $T_{\mathrm{diff}} = E' \setminus I \subseteq E' \setminus \{v\}$ of size at most $j$ (at most $\binom{k_i - 1}{\le j}$ choices), while simultaneously $T_{\mathrm{diff}} \subseteq V$ has at most $\binom{|V|}{\le j}$ choices. Summing over $(A^*, v)$ and $Y^*$ proves~(eq:cliff-switch).

**Lemma (Uniform $c$-badness of all large proper subsets).** 
Define
\[
  \cF_{\mathrm{surv}}^*(A) \;:=\; \bigl\{F \in \cF_{\mathrm{top}}(A) : \text{no } I \in \cC_{\mathrm{cliff}}(A) \text{ satisfies } I \subseteq F\bigr\}.
\]
For every $A \in \cI(\cH)$, every $F \in \cF_{\mathrm{surv}}^*(A)$, and every proper subset $J \subsetneq F$ with $|J| \ge k_{i+1}$, we have $J \in \cI(\cH_A)$ and $p_J^{\cH_A, \rho'} < (c\rho')^{|J|}$.

**Proof.** 
Since $F \in \cH_A$ and $\cH_A$ is an antichain, $J \in \cI(\cH_A)$. Suppose for contradiction that $p_J^{\cH_A, \rho'} \ge (c\rho')^{|J|}$. Write $F \setminus J = \{v_1, \dots, v_d\}$ ($d \ge 1$) and set $K_t := J \sqcup \{v_1, \dots, v_t\}$ for $0 \le t \le d$. Because $K_d = F \in \cH_A$ has $p_{K_d}^{\cH_A, \rho'} = 0 < (c\rho')^{|K_d|}$, let $t^* \in \{1, \dots, d\}$ be minimal with $p_{K_{t^*}}^{\cH_A, \rho'} < (c\rho')^{|K_{t^*}|}$. Then $I^* := K_{t^*} \subseteq F$ obeys $|I^*| \ge |J| + 1 > k_{i+1}$ and $p_{I^* \setminus \{v_{t^*}\}}^{\cH_A, \rho'} = p_{K_{t^* - 1}}^{\cH_A, \rho'} \ge (c\rho')^{|I^*| - 1}$, placing $I^* \in \cC_{\mathrm{cliff}}(A)$ by~(eq:cliff-def) inside $F$ and contradicting $F \in \cF_{\mathrm{surv}}^*(A)$.

We now present the two-rule outer decision tree that converts uniform $c$-badness into exponential survival decay while spending potential $\alpha B_{\rho'} + \mu_D D(\cdot, \rho')$ with exact unit gain on stripped singletons. Requiring $\beta < 1/e$ (so $\ln(1/\beta) - 1 > 0$) ensures that branching on a $\beta$-bad set $I$ increases $M_{\rho'}$ faster than $(-\ln(1 - \rho')) B_{\rho'}$, driving down the slack $D$ and the combined potential $\Psi$ at zero cover cost.

**Theorem (Two-rule outer-tree drift and survival contraction).** 
Let $\cH_0 \subseteq 2^{V_0'} \setminus \{\emptyset\}$ be an antichain on a finite set $V_0'$, and fix $\rho' \in (0, 1)$ and $0 < c < \beta < 1/e$. Form a finite rooted decision tree $\cT$ starting at $(V_0', \cH_0, C = \emptyset, W = \emptyset)$ by repeatedly applying at each state $(V, \cH, C, W)$ the first applicable rule below until neither applies:

- \textup{(Singleton stripping.)} If $S := \{v \in V : \{v\} \in \cH\} \neq \emptyset$, transition with weight $1$ to $(V \setminus S,\, \cH - S,\, C,\, W \sqcup S)$, where $\cH - S := \{E \in \cH : E \cap S = \emptyset\}$.

- \textup{($\beta$-bad set branching.)} Else if some $I \in \cI(\cH) \setminus \{\emptyset\}$ has $p_I := p_I^{\cH, \rho'} < (\beta\rho')^{|I|}$, pick one such $I$, note $p_I \in (0, 1)$, and branch to $(V \setminus I,\, \Min\{E \setminus I : E \in \cH\},\, C \sqcup I,\, W)$ with weight $p_I$ and to $(V,\, \Min(\cH \cup \{I\}),\, C,\, W)$ with weight $1 - p_I$.

Let $\cL$ be the set of leaves of $\cT$, with leaf weights $\pi_\ell > 0$ ($\sum_{\ell \in \cL} \pi_\ell = 1$) and leaf states $(V_\ell, \cH_\ell, C_\ell, W_\ell)$. Then:

- \textup{(Exact unit-gain potential drift.)} For every $\alpha \ge 1$ and $\mu_D > 0$ satisfying $\mu_D(-\ln(1 - \rho')) \ge \frac{\alpha}{\ln(1/\beta) - 1}$, defining $\Psi(\cH) := \alpha B_{\rho'}(\cH) + \mu_D D(\cH, \rho')$ yields, for every $q > 0$,
\begin{equation}
  \sum_{\ell \in \cL} \pi_\ell\,q\,|W_\ell| \;\le\; q\Bigl(\Psi(\cH_0) - \sum_{\ell \in \cL} \pi_\ell\,\Psi(\cH_\ell)\Bigr).
\end{equation}

- \textup{(Survival contraction.)} For every $c$-bad set $J \in \cI(\cH_0) \setminus \{\emptyset\}$ (meaning $p_J^{\cH_0, \rho'} < (c\rho')^{|J|}$), setting $\cL_{\mathrm{alive}}(J) := \{\ell \in \cL : J \cap W_\ell = \emptyset \text{ and } J \setminus C_\ell \in \cI(\cH_\ell)\}$, we have $\sum_{\ell \in \cL_{\mathrm{alive}}(J)} \pi_\ell < (c / \beta)^{|J|}$.

- \textup{(Exponential per-edge survival decay.)} When $\cH_0 = \cH_A$ on $V_0' = V_A$ and $F \in \cF_{\mathrm{surv}}^*(A)$ ($k_{i+1} < |F| \le k_i$), the set of leaves $\ell \in \cL$ satisfying $F \cap W_\ell = \emptyset$ and $\min\{|F'| : F' \in \cH_\ell,\, F' \subseteq F \setminus C_\ell\} > k_{i+1}$ has total weight strictly less than $\binom{k_i}{\le k_i - k_{i+1}}(c / \beta)^{k_{i+1}}$.

**Proof.** 
Every transition maintains that $\cH$ is an antichain on $V$ with $\emptyset \notin \cH$ and $V_0' = V \sqcup C \sqcup W$, while strictly decreasing $(|V|, |\cI(\cH)|) \in \mathbb{N}^2$ lexicographically, so $\cT$ is finite. By induction down $\cT$, the leaf events $E_\ell := \{C_\ell \sqcup R'' : R'' \in \cI(\cH_\ell)\}$ partition $\cI(\cH_0)$ with $\pi_\ell = \mu_{\rho'}^{\cH_0}(E_\ell)$, conditional law $(R \setminus C_\ell \mid R \in E_\ell) \sim \mu_{\rho'}^{\cH_\ell}$ on $V_\ell$, and global leaf $\beta$-spreadness: $p_{I'}^{\cH_\ell, \rho'} \ge (\beta\rho')^{|I'|}$ for every $I' \in \cI(\cH_\ell)$.

For~(a), put $\lambda_D := \mu_D(-\ln(1 - \rho')) \ge \frac{\alpha}{\ln(1/\beta) - 1}$, so $\Psi(\cH) = \alpha B_{\rho'}(\cH) + \lambda_D \tD(\cH, \rho')$. At an internal node $(V, \cH, C, W)$ under Rule~(1) ($S \neq \emptyset$), we have $\Delta B = -|S|$, $\Delta M = \ln(1 - \rho')|S|$, $\Delta \tD = 0$, and cover cost $q|S| \le \alpha q|S| = q(-\Delta \Psi)$.

Under Rule~(2) ($p_I < (\beta\rho')^{|I|}$), Lemma~(lem:hardcore)(1) gives $\Delta B = p_I |I|\frac{1 - \rho'}{\rho'} > 0$ while $\Delta M = p_I \ln\frac{(\rho')^{|I|}}{p_I} - (1 - p_I)\ln(1 - p_I) > p_I |I|\ln(1/\beta) > 0$. Since $-\ln(1 - \rho') \le \frac{\rho'}{1 - \rho'}$, we obtain $\Delta \tD < -(\ln(1/\beta) - 1)\Delta B$ and hence $\Delta \Psi < \bigl(\alpha - \lambda_D(\ln(1/\beta) - 1)\bigr)\Delta B \le 0$, with step cover cost $0$. Summing over all internal nodes yields~(eq:outer-drift).

For~(b), every $\ell \in \cL_{\mathrm{alive}}(J)$ satisfies $p_{J \setminus C_\ell}^{\cH_\ell, \rho'} \ge (\beta\rho')^{|J \setminus C_\ell|} \ge (\beta\rho')^{|J|}$ by leaf $\beta$-spreadness, so
\[
  (\beta\rho')^{|J|} \sum_{\ell \in \cL_{\mathrm{alive}}(J)} \pi_\ell \;\le\; \sum_{\ell \in \cL_{\mathrm{alive}}(J)} \Prb_{\mu_{\rho'}^{\cH_0}}\bigl(R \in E_\ell,\; J \subseteq R\bigr) \;\le\; p_J^{\cH_0, \rho'} \;<\; (c\rho')^{|J|},
\]
and dividing by $(\beta\rho')^{|J|}$ finishes~(b).

For~(c), fix $F \in \cF_{\mathrm{surv}}^*(A)$ and any leaf $\ell$ with $F \cap W_\ell = \emptyset$ such that every $F' \in \cH_\ell$ inside $F \setminus C_\ell$ has $|F'| \ge k_{i+1} + 1$. Because $F \in \cH_A$, $F \setminus C_\ell \notin \cI(\cH_\ell)$ contains some $F' \in \cH_\ell$. Pick $u_\ell \in F'$ and set $J_\ell := (F' \setminus \{u_\ell\}) \sqcup (F \cap C_\ell) \subsetneq F$. Then $|J_\ell| \ge k_{i+1}$ (so $J_\ell$ is $c$-bad by Lemma~(lem:uniform-bad)), $J_\ell \cap W_\ell = \emptyset$, and $J_\ell \setminus C_\ell = F' \setminus \{u_\ell\} \in \cI(\cH_\ell)$, whence $\ell \in \cL_{\mathrm{alive}}(J_\ell)$. Union-bounding part~(b) over the at most $\binom{k_i}{\le k_i - k_{i+1}}$ proper subsets $J \subsetneq F$ of size at least $k_{i+1}$ proves~(c).

## Filtration-Free Finite-Tree Recursions and Proof of Theorem~(thm:main-cover
)

Figure~(fig:architecture) displays how the four threshold regimes of Theorem~(thm:main-cover)(a) and the phase split at $\rho_0 = \frac{1}{2\Delta_0}$ combine into the two finite-tree recursions proved in this section.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[
  >=Stealth,
  box/.style={draw=blue!45!black, fill=blue!4!white, rounded corners=2pt, font=\footnotesize, inner sep=3.5pt, text width=#1, align=flush center},
  branch/.style={draw=green!35!black, fill=green!4!white, rounded corners=2pt, font=\footnotesize, inner sep=3.5pt, text width=#1, align=flush center},
  split/.style={draw=orange!60!black, fill=orange!6!white, rounded corners=2pt, font=\footnotesize, inner sep=3.5pt, text width=#1, align=flush center}
]
  \node[box=12.16cm] (top) {**Component Reduction:** $\cF_0 = \Min(\cF) = \bigsqcup_{\alpha \in \cA} \cF_{0, \alpha}$ ($M_p, \tau_q$ additive)\\reduces Theorem~(thm:main-cover) to a single connected component $(N_{\mathrm{cc}}, r_0, \Delta_0, M_{\mathrm{cc}})$};

  \node[branch=2.55cm, below=0.52cm of top.south west, anchor=north west] (lin) {**Linear $5 r_0$**\\Lemma~(lem:small-edge)(2)(i)\\(integer-optimal)};
  \node[branch=4.45cm, right=0.32cm of lin.north east, anchor=north west] (har) {**Harris ($\rho_0 < \frac{1**{2\Delta_0}$)}\\$p \ge 1{,}800\Delta_0\ln(e r_0\Delta_0)\,q$ or\\$\min(p, \frac{1}{2\Delta_0}) \ge 900\ln(e r_0\Delta_0)\,q$\\Prop.~(prop:harris-thinning) (no tree;\\direct via $h$-MVT)};
  \node[split=4.04cm, right=0.32cm of har.north east, anchor=north west] (mvt) {**1D Lagrange MVT**\\**on $t^{-1**h(t^2)$}\\$\rho_0 \in (0, \frac{2}{3})$,\\$B_{\rho_0} + \tD \le \frac{10}{7}\frac{M_p}{-\ln(1-p)}$\\$r_0 \le K_{\mathrm{floor}}$: Lem.~(lem:small-edge)(2)(i)\\$M_{\rho_0} \le \frac{1}{10}$: Lem.~(lem:park-pham)(2)};

  \coordinate[below=0.45cm of mvt.south] (corridor);
  \coordinate[below=0.90cm of mvt.south] (botrow);

  \node[box=5.82cm, anchor=north west] (loc) at (top.west |- botrow) {**Local-Degree Regime**\\($20{,}000 X_{\mathrm{cc}}$, $\rho_0 \ge \frac{1}{2\Delta_0}$)\\Prop.~(prop:backward-tree)(b): fiber $\Delta_0\binom{k_i - 1}{\le j}$,\\$M_{\mathrm{cc}}$ vs.\ vertex-disjoint packing};
  \node[box=5.82cm, anchor=north east] (glob) at (top.east |- botrow) {**Global Regime**\\($6{,}500(\ln N_{\mathrm{cc}})\ln(e r_0)$)\\Prop.~(prop:backward-tree)(a): fiber $\binom{|V'|}{\le j}$,\\Abel stall (Lem.~(lem:abel-stall))};

  \draw[->, thick, blue!45!black] (top.south -| lin.north) -- (lin.north);
  \draw[->, thick, blue!45!black] (top.south -| har.north) -- (har.north);
  \draw[->, thick, blue!45!black] (top.south -| mvt.north) -- (mvt.north);

  \draw[thick, orange!60!black] (mvt.south) -- (corridor);
  \draw[->, thick, orange!60!black] (corridor) -| (glob.north);
  \draw[->, thick, orange!60!black] (corridor) -| (loc.north);
  \draw[->, thick, orange!60!black] (corridor -| har.south) -- (har.south) node[pos=0.42, left, font=\scriptsize, orange!60!black] {$X_{\mathrm{cc}},\,\rho_0 < \frac{1}{2\Delta_0}$};
\end{tikzpicture}
\caption{Component-localized proof architecture for Theorem~(thm:main-cover)(a). Passing to $2$-section connected components separates all four regimes of $K_*(\cF_0)$ and the $\min(p, \frac{1}{2\Delta_0})$ Harris branch; below $\rho_0 = \frac{1}{2\Delta_0}$ (both directly and from the $X_{\mathrm{cc}}$ branch after MVT extraction) Proposition~(prop:harris-thinning) closes without an outer tree, whereas above $\frac{1}{2\Delta_0}$ the bipartite gadget $\cH_{\mathrm{bip}}(a, b)$ of Section~(subsec:benchmarks) necessitates Proposition~(prop:backward-tree)(b).}
\end{figure}

### Single-window filtration-free Harris-thinning bound (\texorpdfstring{$\rho_0 < \frac{1
{2\Delta_0}$}{rho\_0 < 1/(2 Delta\_0)})}

When $\rho_0 < \frac{1}{2\Delta_0}$, Lemma~(lem:hardcore)(4) gives $p_J^{\cH_A, \rho_t} > (\frac{1}{2}\rho_t)^{|J|}$ on every proper subset of a top-window edge, placing all of $\cF_{\mathrm{top}}(A)$ directly into $\cC_{\mathrm{cliff}}(A)$ at $c = \frac{1}{2}$ with full-edge prefactor $1$ and closing the bounded-degree single-log regime via a short backward induction. (Section~(subsec:benchmarks) shows via $\cH_{\mathrm{bip}}(a, b)$ that this fails once $\rho_0 \ge \Omega(1/\Delta_0)$.)

**Proposition (Single-window Harris-thinning single-log bound).** 
Let $\cF \subseteq 2^V \setminus \{\emptyset\}$ be an antichain of maximum edge size $r_0 \ge 1$ and maximum degree $\Delta(\cF) \le \Delta_0$ ($\Delta_0 \ge 1$). Let $\rho_0 \in \bigl(0, \frac{1}{2\Delta_0}\bigr)$, $q > 0$, $d_{\mathrm{H}} \in (0, \frac{1}{10}]$, and $K_{\mathrm{sr}} \ge 30$ satisfy
\[
  L \;:=\; \frac{\rho_0}{q} \;\ge\; \max\Bigl(180,\;\; 6\,K_{\mathrm{sr}},\;\; 4\,d_{\mathrm{H}}^{-1}\Bigr)\,\ln(e\,r_0\,\Delta_0).
\]
Then $\tau_q(\cF) \le M(K_{\mathrm{sr}})\,(1 + d_{\mathrm{H}})\,q\,B_{\rho_0}(\cF)$.

**Proof.** 
Set $M_{\mathrm{H}} := M(K_{\mathrm{sr}}) > 1$ and $K_{\mathrm{floor}} := \frac{L}{2 K_{\mathrm{sr}}} \ge 3\ln(e r_0 \Delta_0) \ge 3$. If $r_0 \le K_{\mathrm{floor}}$, then $\rho_0 \ge 2 K_{\mathrm{sr}} r_0 q > K_{\mathrm{sr}} r_0 q$, so Lemmas~(lem:small-edge)(2)(i) and~(lem:hardcore)(3) close immediately.

Assume $r_0 > K_{\mathrm{floor}} \ge 3\ln(e r_0)$ (which forces $r_0 \ge 10$). Define $k_0 := r_0$ and $k_t := \lfloor k_{t-1}/2 \rfloor$, stopping at the first $s \ge 1$ with $k_s \le K_{\mathrm{floor}}$ ($1 \le s \le \log_2 r_0 < r_0$). Set $\gamma := \frac{1}{2s}$, $\rho_t := \frac{(1 - \gamma)\rho_{t-1}}{1 - \gamma\rho_{t-1}}$ for $1 \le t \le s$ (so $\frac{1}{2}\rho_0 \le \rho_t < \rho_0 < \frac{1}{2\Delta_0}$), and $\alpha_t := 1 + \frac{d_{\mathrm{H}}(s - t)}{s}$. Fix a total order $<$ on $V$ (with size-then-lex order $\prec_{\mathrm{sz}}$ on $2^V$).

We prove by backward induction on $t = s, s - 1, \dots, 0$ that every triple $(V', \cH, \cG)$ of antichains $\cG \subseteq \cH \subseteq 2^{V'} \setminus \{\emptyset\}$ with $\Delta(\cH) \le \Delta_0$ and $\rank(\cG) \le k_t$ obeys $\tau_q(\cG) \le M_{\mathrm{H}}\,\alpha_t\,q\,B_{\rho_t}(\cH)$.

At the base $t = s$, $\rank(\cG) \le k_s \le K_{\mathrm{floor}}$ and $\rho_s \ge \frac{1}{2}\rho_0 = K_{\mathrm{sr}} K_{\mathrm{floor}} q \ge K_{\mathrm{sr}} k_s q$, so Lemmas~(lem:small-edge)(2)(i) and~(lem:hardcore)(3) (with $\alpha_s = 1$) give $\tau_q(\cG) \le M_{\mathrm{H}} q B_{\rho_s}(\cH)$.

For the inductive step $t \to t - 1$, fix $(V', \cH, \cG)$ with $\rank(\cG) \le k_{t-1}$. For each $A \in \cI(\cH)$, Lemma~(lem:thinning)(1) gives $\Delta(\cH_A) \le \Delta(\cH) \le \Delta_0$. Apply Section~(sec:switching-tree) with $\cG_{\mathrm{rem}} := \cG$, window $(k_{t-1}, k_t)$, and $c := \frac{1}{2}$ at $(\rho_{t-1}, \rho_t)$. Because $\rho_t < \frac{1}{2\Delta_0}$, Lemma~(lem:hardcore)(4) gives $p_{F \setminus \{v\}}^{\cH_A, \rho_t} > (\frac{1}{2}\rho_t)^{|F| - 1}$ for every $F \in \cF_{\mathrm{top}}(A)$ and $v \in F$, so $\cF_{\mathrm{top}}(A) \subseteq \cC_{\mathrm{cliff}}(A)$ with full-edge prefactor $1$ in Lemma~(lem:cliff-switching).

Every $E \in \cG$ disjoint from $S_{\cH}(A)$ contains a $\prec_{\mathrm{sz}}$-first $F_A(E) \in \cK_A^*$ inside $E \setminus A$. Collecting $\cG_A := \{F_A(E) : E \in \cG,\, E \cap S_{\cH}(A) = \emptyset,\, F_A(E) \notin \cF_{\mathrm{top}}(A)\} \subseteq \cH_A$ gives $\rank(\cG_A) \le k_t$ and $\tau_q(\cG) \le q|S_{\cH}(A)| + w_q(\cF_{\mathrm{top}}(A)) + \tau_q(\cG_A)$.

At step $t$, $R_{t-1} := \frac{\frac{1}{2}\gamma(\rho_{t-1}/q)}{1 - \gamma\rho_{t-1}} > \frac{L}{8 s} \ge R_{\min} := \frac{\ln 2}{8}\max(180, 6 K_{\mathrm{sr}}, 4 d_{\mathrm{H}}^{-1})$ obeys $R_{\min} > 15.595$ and $R_{\min} - 1 \ge (\frac{\ln 2}{2} - \frac{1}{10}) d_{\mathrm{H}}^{-1} > 0.2465 d_{\mathrm{H}}^{-1}$. Thus $b := \frac{2}{\sqrt{R_{\min}}} < 0.5065 < e^{-0.68}$ and $\frac{\sqrt{R_{\min}}}{2(1 - R_{\min}^{-1})} b^3 = \frac{4}{R_{\min} - 1} < 16.23\,d_{\mathrm{H}}$. Since $k := k_{t-1} > K_{\mathrm{floor}} \ge 3 + 3\ln(r_0\Delta_0)$ and $k_t \ge \frac{k - 1}{2} \ge 2$, summing Lemma~(lem:cliff-switching) ($\Delta(\cG) \le \Delta_0$, $\binom{k - 1}{\le j} \le 2^{k - 1}$, $r_0 \ge 10$, $s \le \log_2 r_0$) gives
\begin{align*}
  \sum_{A \in \cI(\cH)} \nu_\gamma(A)\,w_q\bigl(\cF_{\mathrm{top}}(A)\bigr)
  &\;\le\; \frac{\Delta_0 \sqrt{R_{\min}}}{2(1 - R_{\min}^{-1})}\,b^k\,q\,B_{\rho_{t-1}}(\cH) \\*
  &\;<\; 16.23\,d_{\mathrm{H}}\,\Delta_0(r_0\Delta_0)^{-2.04}\,q\,B_{\rho_{t-1}}(\cH) \;<\; \frac{d_{\mathrm{H}}}{s}\,q\,B_{\rho_{t-1}}(\cH).
\end{align*}
Averaging over $A \sim \nu_\gamma$ via Lemma~(lem:thinning)(1) (using $1 < M_{\mathrm{H}}$, $\alpha_t \ge 1$, and $\alpha_t + \frac{d_{\mathrm{H}}}{s} = \alpha_{t-1}$) completes the induction; evaluating at $t = 0$ on $(V, \cF, \cF)$ proves the proposition.

### Abel stall lemma and unified filtration-free finite-tree one-pass recursion

In the global regime, tracking all bucket levels simultaneously in a single $T$-step pass requires showing that any surviving edge stalls sufficiently often at some level $j'$ relative to the level's rank $k_{j'}$; this is accomplished in five lines by Abel summation.

**Lemma (Abel-summation stall lemma).** 
Let $s \ge 1$ be an integer, let $k_0 > k_1 > \dots > k_{s-1} > 0$, $\Lambda > 0$, and $A > 0$, and let $0 \le i_0 \le i_1 \le \dots \le i_T \le s - 1$ be any nondecreasing integer sequence of length $T + 1$. For each $r \in \{0, \dots, s - 1\}$, let $m_r := |\{t \in \{1, \dots, T\} : i_{t-1} = i_t = r\}|$ be the number of stall steps at level $r$. If $T > (s - 1) + A\,\Lambda\,\ln\bigl(\frac{e\,k_0}{k_{s-1}}\bigr)$, then there exists $j' \in \{0, \dots, s - 1\}$ with $m_{j'} \ge 1$ such that $\sum_{r = j'}^{s - 1} m_r k_r > A\,k_{j'}\,\Lambda$.

**Proof.** 
Set $S_j := \sum_{r = j}^{s - 1} m_r k_r$ for $0 \le j \le s - 1$ and $S_s := 0$. Suppose for contradiction that $S_j \le A k_j \Lambda$ for every $j$ with $m_j \ge 1$. Then $S_j \le A k_j \Lambda$ holds for all $0 \le j \le s - 1$: if $m_j = 0$, either $S_j = 0$ or the least $j_1 > j$ with $m_{j_1} \ge 1$ gives $S_j = S_{j_1} \le A k_{j_1}\Lambda < A k_j \Lambda$. Using $m_r = (S_r - S_{r+1})/k_r$ and $1 - y \le -\ln y$ for $y := k_r / k_{r-1} \in (0, 1)$, Abel summation yields
\[
  \sum_{r = 0}^{s - 1} m_r \;=\; \frac{S_0}{k_0} + \sum_{r = 1}^{s - 1} S_r\left(\frac{1}{k_r} - \frac{1}{k_{r-1}}\right) \;\le\; A\,\Lambda\left(1 + \sum_{r = 1}^{s - 1}\frac{k_{r-1} - k_r}{k_{r-1}}\right) \;\le\; A\,\Lambda\,\ln\!\left(\frac{e\,k_0}{k_{s-1}}\right),
\]
contradicting $\sum_{r=0}^{s-1} m_r \ge T - (s - 1) > A\,\Lambda\,\ln(e k_0 / k_{s-1})$.

Throughout Proposition~(prop:backward-tree), we maintain the ambient filtered hypergraph $\cH$ alongside the target edges $\cG \subseteq \cH$ rather than resetting $\cH \leftarrow \cG$ after each round: on $\{a_1\} \sqcup [2k] \sqcup \{b_1, \dots, b_k\}$ ($k \ge 2$), the singleton-free antichains $\cG := \{\{a_1\} \cup S : S \in \binom{[2k]}{k}\}$ and $\cH := \cG \cup \{\{a_1, b_j\} : 1 \le j \le k\}$ satisfy $\cG \subseteq \cH$ and $\cI(\cH) \subseteq \cI(\cG)$ (so $M_{1/2}(\cG) \le M_{1/2}(\cH)$), with $B_{1/2}(\cH) = 1 + O(k 2^{-k})$ (since $a_1 \in Y$ forces $Y \cap \{b_1, \dots, b_k\} = \emptyset$, an event of probability $O(2^{-k})$), whereas resetting $\cH \leftarrow \cG$ inflates $B_{1/2}$ to $B_{1/2}(\cG) \sim \frac{2}{3\sqrt{\pi}}\sqrt{k}$.

The scaling balances governing the two regimes of Proposition~(prop:backward-tree) determine both threshold multipliers. In the global regime~(a), tracking all $s = O((\ln N_{\mathrm{cc}})\ln r_0)$ rank buckets simultaneously in one $T$-step pass and using Abel summation (Lemma~(lem:abel-stall)) replaces a naive per-bucket restart cost of $O((\ln N_{\mathrm{cc}})^2\ln(e r_0))$ by $T = O((\ln N_{\mathrm{cc}})\ln(e r_0))$, matching the single-step switching requirement $L / T = \Omega(1)$. In the local-degree regime~(b), constant-factor geometric rank contraction ($k_{i+1} = \lfloor \frac{4}{5} k_i \rfloor$) takes only $s = O(\ln r_0)$ steps, local-degree fibers $\Delta_0\binom{k_i - 1}{\le j}$ require $K_{\mathrm{floor}} \gtrsim \ln(e\Delta_0)$, and paying $T_{\mathrm{extra}} \asymp E_{\mathrm{eff}} / K_{\mathrm{floor}}$ extra stalls to beat either $M_0$ or a maximal vertex-disjoint packing at $\rho_0 \ge \frac{1}{2\Delta_0}$ yields $T \asymp \ln r_0 + E_{\mathrm{eff}} / L$; balancing $L \gtrsim T$ produces the square-root scale $\min(\sqrt{\ln M_{\mathrm{cc}}},\, \sqrt{r_0\ln(2\Delta_0)})$ in $X_{\mathrm{cc}}$. Throughout Proposition~(prop:backward-tree), fix
\begin{equation}
  \beta \;:=\; e^{-5/2},
  \qquad
  \sigma \;:=\; \frac{2}{3} \;\;\bigl(\sigma(\ln(1/\beta) - 1) = 1\bigr).
\end{equation}

**Proposition (Unified filtration-free finite-tree one-pass bound).** 
Let $\cF \subseteq 2^V \setminus \{\emptyset\}$ be an antichain on $|V| = N_0 \ge 2$ of maximum edge size $r_0 \in [2, N_0]$, maximum degree $\Delta(\cF) \le \Delta_0$ ($\Delta_0 \ge 1$), and edge count $M_0 := \max(2, |\cF|)$, and define $X_0$ as in~(eq:Xcc-def) (with $M_0$ in place of $M_{\mathrm{cc}}$). Let $\rho_0 \in (0, 2/3)$, $q > 0$, $K_{\mathrm{sr}} \ge 30$, $d_{\mathrm{sw}} > 0$, and $C_{\mathrm{scale}} \ge 1$. Put $M_* := M(K_{\mathrm{sr}})$, $L := \rho_0 / q$, and $K_{\mathrm{floor}} := \frac{\sigma}{K_{\mathrm{sr}}} L = \frac{2 L}{3 K_{\mathrm{sr}}}$, assume $r_0 > K_{\mathrm{floor}}$, and define
\[
  \tPsi_0(\cF, \rho_0) \;:=\; (1 + d_{\mathrm{sw}})\bigl(B_{\rho_0}(\cF) + \tD(\cF, \rho_0)\bigr).
\]

- \textup{(Global vertex-count regime.)} Assume $N_0 \ge r_0 > 211{,}385$, put $\Lambda := \ln N_0$, and suppose $L \ge 585\,C_{\mathrm{scale}}\,\Lambda\,\ln(e r_0)$, $K_{\mathrm{floor}} \ge \frac{39}{10}\,\Lambda\,\ln(e r_0)$, and $d_{\mathrm{sw}} \ge 10^{-14} / C_{\mathrm{scale}}$. Then
\[
  \tau_q(\cF) \;\le\; M_*\,q\,\tPsi_0(\cF, \rho_0) + \frac{4 K_{\mathrm{floor}}\,e^{-\frac{1}{20} K_{\mathrm{floor}}\Lambda}}{1 - e^{-\frac{1}{20}\Lambda}}\,q.
\]
In particular, at $K_{\mathrm{sr}} = 100$, $d_{\mathrm{sw}} = \frac{1}{100}$, and $C_{\mathrm{scale}} = 1$, we have $M_* < 1.0326$, $K_{\mathrm{floor}} = \frac{1}{150} L \ge \frac{39}{10}\Lambda\ln(e r_0) > 634.15$, and $\tau_q(\cF) \le M_*\,q\,\tPsi_0(\cF, \rho_0) + 10^{-50}\,q$.

- \textup{(Local-degree / edge-count regime.)} If $r_0 > 47{,}034$, $\rho_0 \ge \frac{1}{2\Delta_0}$, $L \ge 1{,}800\,C_{\mathrm{scale}}\,X_0$, $K_{\mathrm{floor}} \ge 12\,X_0$, $d_{\mathrm{sw}} \ge 10^{-12} / C_{\mathrm{scale}}$, and $P_{\mathrm{tail}} \in [105, K_{\mathrm{floor}}]$, then
\[
  \tau_q(\cF) \;\le\; \bigl(M_* + 2(\ln 3)\,e^{-P_{\mathrm{tail}}}\bigr)\,q\,\tPsi_0(\cF, \rho_0) + 2\,e^{-P_{\mathrm{tail}}}\,q.
\]
In particular, at $K_{\mathrm{sr}} = 100$, $d_{\mathrm{sw}} = \frac{1}{100}$, $C_{\mathrm{scale}} = 1$, and $P_{\mathrm{tail}} = 105$, we have $K_{\mathrm{floor}} = \frac{1}{150} L \ge 12 X_0 > 141.10 > 105$ and $\tau_q(\cF) \le (M_* + 10^{-44})\,q\,\tPsi_0(\cF, \rho_0) + 10^{-44}\,q$.

**Proof.** 
We build a single finite-tree Markov kernel shared by parts~(a) and~(b). Notice that $q = \rho_0 / L < 10^{-4} < 1$ in both regimes.

We first fix the bucket schedules and the linear fugacity schedule using~(eq:tree-consts). In~(a), set $c := e^{-19/6}$ (so $c / \beta = e^{-2/3}$), $k_0 := r_0$, and $k_{i+1} := \lfloor (1 - \frac{2}{5\Lambda}) k_i \rfloor$, stopping at the first $s \ge 1$ with $k_s \le K_{\mathrm{floor}}$.

Since $r_0 \ge 211{,}386$ ($\Lambda > \ln 211{,}385 > 12.2614$), we have $K_{\mathrm{floor}} \ge \frac{39}{10}\Lambda\ln(e r_0) > 634.15$ ($\lceil K_{\mathrm{floor}} \rceil \ge 635$) and $\frac{2}{5\Lambda} k_i > 20 > 1$, giving $k_0 > \dots > k_{s-1} > K_{\mathrm{floor}} \ge k_s \ge 613$ and $u_i := \frac{k_i - k_{i+1}}{k_i} < \frac{2}{5\Lambda} + \frac{1}{635} < 0.035$. Also $s - 1 \le \frac{5}{2}\Lambda\ln(r_0 / k_{s-1})$, so setting $T := s + \lfloor \frac{5}{2}\Lambda\ln(\frac{e r_0}{k_{s-1}}) \rfloor$ gives $T > (s - 1) + \frac{5}{2}\Lambda\ln(e r_0 / k_{s-1})$ and $T < 5\Lambda\ln(e r_0) < 2 K_{\mathrm{floor}}$.

In~(b), set $c := e^{-7/2}$ (so $c / \beta = e^{-1}$), $k_0 := r_0$, and $k_{i+1} := \lfloor \frac{4}{5} k_i \rfloor$, stopping at the first $s \ge 1$ with $k_s \le K_{\mathrm{floor}}$. Since $r_0 \ge 47{,}035$, we have $X_0 \ge \ln(e r_0) > 11.758$, $K_{\mathrm{floor}} \ge 12 X_0 > 141.10$ ($\lceil K_{\mathrm{floor}} \rceil \ge 142$), $k_0 > \dots > k_{s-1} > K_{\mathrm{floor}} \ge k_s \ge 113$, and $u_i \le \frac{1}{5} + \frac{1}{142} < 0.208$. Because $\ln(5/4) > \frac{1}{5}$, $\ln r_0 \le X_0 - 1$, and $\ln K_{\mathrm{floor}} > 4$, we obtain $s - 1 \le \frac{\ln(r_0 / K_{\mathrm{floor}})}{\ln(5/4)} < 5(X_0 - 5)$.

Still in~(b), put $E_{\mathrm{eff}} := \min\bigl(\ln M_0,\, r_0\ln(2\Delta_0) + \ln(r_0\Delta_0)\bigr) \le X_0^2 + 2 X_0$, $c_2 := \frac{1}{8}$, $T_{\mathrm{extra}} := \lceil \frac{E_{\mathrm{eff}} + P_{\mathrm{tail}}}{c_2 K_{\mathrm{floor}}} \rceil$, and $T := s + T_{\mathrm{extra}}$. Using $c_2 K_{\mathrm{floor}} \ge \frac{3}{2} X_0$ and $P_{\mathrm{tail}} \le K_{\mathrm{floor}}$ (so $\frac{P_{\mathrm{tail}}}{c_2 K_{\mathrm{floor}}} \le 8$) gives
\[
  T \;<\; \bigl(5(X_0 - 5) + 1\bigr) + \left(\frac{2}{3} X_0 + \frac{4}{3} + 8 + 1\right) \;=\; \frac{17}{3} X_0 - \frac{41}{3} \;<\; 6\,X_0 \;\le\; \frac{1}{2}\,K_{\mathrm{floor}} \;<\; K_{\mathrm{floor}}.
\]

In both~(a) and~(b), we decrease the hard-core fugacity linearly rather than the edge density $\rho_t$, defining the *linear fugacity schedule*
\begin{equation}
  \lambda_{\rho_t} := \lambda_{\rho_0}\left(1 - \frac{t}{T}(1 - \sigma)\right),
  \qquad
  \rho_t := \frac{\lambda_{\rho_t}}{1 + \lambda_{\rho_t}} \in (0, \rho_0] \quad (0 \le t \le T),
\end{equation}
and step thinning rates $\gamma_t := 1 - \frac{\lambda_{\rho_t}}{\lambda_{\rho_{t-1}}} = \frac{1 - \sigma}{T - (t - 1)(1 - \sigma)} \in (0, 1)$ ($1 \le t \le T$). Choosing linear fugacity maintains a uniform lower bound $\frac{\gamma_t\rho_{t-1}}{1 - \gamma_t\rho_{t-1}} = \frac{1 - \sigma}{T}\frac{\lambda_{\rho_0}}{1 + \lambda_{\rho_t}} > \frac{1 - \sigma}{T}\rho_0$ on every step's switching base while concavity of $\ln(1 + x)$ preserves $-\ln(1 - \rho_t) \ge -\ln(1 - \rho_T) \ge \sigma(-\ln(1 - \rho_0))$ throughout the pass (with $\rho_t = \frac{(1 - \gamma_t)\rho_{t-1}}{1 - \gamma_t\rho_{t-1}}$ and $\rho_T > \sigma\rho_0$).

Put $\alpha_t := 1 + d_{\mathrm{sw}}\frac{T - t}{T}$, $\mu_D := \frac{1 + d_{\mathrm{sw}}}{-\ln(1 - \rho_0)}$, and $\tPsi_t(\cH) := \alpha_t B_{\rho_t}(\cH) + \mu_D D(\cH, \rho_t)$. Then $-\ln(1 - \rho_t) \ge \sigma(-\ln(1 - \rho_0))$ gives
\[
  \mu_D\bigl(-\ln(1 - \rho_t)\bigr) \;\ge\; \sigma(1 + d_{\mathrm{sw}}) \;=\; \frac{1 + d_{\mathrm{sw}}}{\ln(1/\beta) - 1} \;\ge\; \frac{\alpha_t}{\ln(1/\beta) - 1}
\]
for every $0 \le t \le T$.

Next we define the finite Markov transition kernel without any $\sigma$-algebras. Fix a total order $<$ on $V$ (with size-then-lex order $\prec_{\mathrm{sz}}$ on $2^V$) and define $\bkt(m) := i$ if $k_{i+1} < m \le k_i$ ($0 \le i < s$) and $\bkt(m) := s$ if $1 \le m \le k_s$. A *state* is any triple $\fs = (V', \cH, \cG)$ of $V' \subseteq V$ and antichains $\cG \subseteq \cH \subseteq 2^{V'} \setminus \{\emptyset\}$ obeying $\rank(\cG) \le r_0$, $\Delta(\cG) \le \Delta_0$, and $|\cG| \le M_0$; partition $\cG = \bigsqcup_{i=0}^s \cG^{(i)}$ by $\bkt(|E|)$ and put $\cG^{> k_s} := \bigsqcup_{i=0}^{s-1} \cG^{(i)}$.

At step $t \in \{1, \dots, T\}$, define the thinning and outer-tree transition weights $\nu_{\gamma_t}(A)\pi_\ell$ from $\fs = (V', \cH, \cG)$ in two stages under the schedule~(eq:lin-fugacity). First, for each $A \in \cI(\cH)$ (weight $\nu_{\gamma_t}(A)$ at $(\cH, \rho_{t-1}, \gamma_t)$), form $S_A := S_{\cH}(A)$, $V_A := V' \setminus (A \sqcup S_A)$, and $\cH_A$. For each $0 \le i < s$, compute $\cG_A^{*,(i)}$, $\cK_A^{*,(i)}$, $\cF_{\mathrm{top}}^{(i)}(A)$, $\cC_{\mathrm{cliff}}^{(i)}(A)$, and $\cF_{\mathrm{surv}}^{*,(i)}(A)$ on $(\cH, \cG^{(i)}, k_i, k_{i+1}, \rho_{t-1}, \rho_t)$ via Section~(sec:switching-tree), and set $\cC^{\mathrm{thin}}(\fs, A) := \{\{u\} : u \in S_A\} \cup \bigcup_{i=0}^{s-1} \cC_{\mathrm{cliff}}^{(i)}(A)$.

Define $\phi_{\fs, A}^{\mathrm{mid}} : \cG \to \cH_A \cup \{\bot\}$ by sending $E \in \cG$ to $\bot$ if $E \cap S_A \neq \emptyset$; else if $E \in \cG^{(s)}$, to the $\prec_{\mathrm{sz}}$-first edge of $\cH_A$ inside $E \setminus A$; else ($E \in \cG^{(i)}$, $0 \le i < s$), letting $F$ be the $\prec_{\mathrm{sz}}$-first edge of $\cK_A^{*,(i)}$ inside $E \setminus A$, send $E$ to $\bot$ if $|F| > k_{i+1}$ and some $I \in \cC_{\mathrm{cliff}}^{(i)}(A)$ satisfies $I \subseteq F$, and to $F$ otherwise.

Second, for each leaf $\ell \in \cL(\cT(\fs, A))$ of Theorem~(thm:outer-tree)'s $2$-rule tree on $(V_A, \cH_A)$ at density $\rho_t$ (weight $\pi_\ell$), put $\cC^{\mathrm{step}}(\fs; A, \ell) := \cC^{\mathrm{thin}}(\fs, A) \cup \{\{u\} : u \in W_\ell\}$. Define $\phi_{\fs, A, \ell} : \cG \to \cH_\ell \cup \{\bot\}$ by sending $E \in \cG$ to $\bot$ if $F := \phi_{\fs, A}^{\mathrm{mid}}(E)$ equals $\bot$ or hits $W_\ell$, and otherwise (since $F \setminus C_\ell \subseteq V_\ell$ cannot lie in $\cI(\cH_\ell)$) to the $\prec_{\mathrm{sz}}$-first edge of $\cH_\ell$ inside $F \setminus C_\ell \subseteq E$.

Set $\fs_{A, \ell} := (V_\ell, \cH_\ell, \cG_{A, \ell})$ with $\cG_{A, \ell} := \{\phi_{\fs, A, \ell}(E) : E \in \cG,\, \phi_{\fs, A, \ell}(E) \neq \bot\} \subseteq \cH_\ell$; by Lemma~(lem:thinning)(1), $\Delta(\cG_{A, \ell}) \le \Delta(\cG) \le \Delta_0$ and $|\cG_{A, \ell}| \le |\cG| \le M_0$. Starting from $\fs_0 := (V, \cF, \cF)$, let $\Omega_T$ denote all $T$-step trajectories $\omega = ((A_1, \ell_1), \dots, (A_T, \ell_T))$ with weights $P(\omega) := \prod_{t=1}^T \nu_{\gamma_t}(A_t)\pi_{\ell_t}$ and visited states $\fs_0(\omega), \dots, \fs_T(\omega)$.

We now run backward induction on $t = T, \dots, 0$ for the cover cost. Define $U_T(\fs) := |\cG^{> k_s}|$ and $U_{t-1}(\fs) := \sum_{A, \ell} \nu_{\gamma_t}(A)\pi_\ell\,U_t(\fs_{A, \ell})$ ($1 \le t \le T$), so $U_0(\fs_0) = \sum_{\omega \in \Omega_T} P(\omega)|\cG_T(\omega)^{> k_s}|$. We claim that every state $\fs = (V', \cH, \cG)$ obeys
\begin{equation}
  \tau_q(\cG) \;\le\; M_*\,q\,\tPsi_t(\cH) + q\,U_t(\fs).
\end{equation}
At $t = T$, we have $\rank(\cG^{(s)}) \le k_s \le K_{\mathrm{floor}}$, $\rho_T > \sigma\rho_0 = K_{\mathrm{sr}} K_{\mathrm{floor}} q \ge K_{\mathrm{sr}} k_s q$, and $q < 1$, so Lemmas~(lem:small-edge)(2)(i) and~(lem:hardcore)(3) ($\alpha_T = 1$, $D \ge 0$) give $\tau_q(\cG) \le \tau_q(\cG^{(s)}) + q|\cG^{> k_s}| \le M_* q\,\tPsi_T(\cH) + q\,U_T(\fs)$.

For the step $t \to t - 1$, every child $(A, \ell)$ satisfies $\tau_q(\cG) \le w_q(\cC^{\mathrm{step}}(\fs; A, \ell)) + \tau_q(\cG_{A, \ell})$, and the switching base is $R_{t-1} := \frac{c\gamma_t(\rho_{t-1}/q)}{1 - \gamma_t\rho_{t-1}} > \frac{c(1 - \sigma)}{T} L$.

In~(a), $R_{t-1} > \frac{e^{-19/6}}{15}\cdot 585\,C_{\mathrm{scale}} = 39\,C_{\mathrm{scale}}\,e^{-19/6} > 1.6436\,C_{\mathrm{scale}}$ ($\ln 1.6436 > 0.4968$). For $j \le k_i - k_{i+1} - 1 < \frac{2}{5\Lambda} k_i$, $\binom{|V'|}{\le j} < 2 e^{\frac{2}{5} k_i}$ and $k_i - j - 1 \ge k_{i+1} > 0.965 k_i \ge 613 \ge 1$ give $\binom{|V'|}{\le j} R_{t-1}^{-(k_i - j - 1)} < 2\,C_{\mathrm{scale}}^{-1} e^{-0.079 k_i}$. Summing Lemma~(lem:cliff-switching) over $j < k_i$ and $k_i \ge \lceil K_{\mathrm{floor}} \rceil \ge 635$ ($T < 2 K_{\mathrm{floor}}$) bounds the switching cost by $\frac{10^{-14}}{C_{\mathrm{scale}}\,T} q B_{\rho_{t-1}}(\cH) \le \frac{d_{\mathrm{sw}}}{T} q B_{\rho_{t-1}}(\cH)$.

In~(b), $R_{t-1} > \frac{e^{-7/2}}{3 \cdot 6}\cdot 1{,}800\,C_{\mathrm{scale}} = 100\,C_{\mathrm{scale}}\,e^{-7/2} > 3.0197\,C_{\mathrm{scale}}$. For $j < \frac{1}{5} k_i$, $\Delta(\cG^{(i)}) \le \Delta_0 \le e^{k_i / 12}$ (as $\ln\Delta_0 \le X_0 \le \frac{1}{12} K_{\mathrm{floor}}$), $\binom{k_i - 1}{\le j} \le e^{h_2(0.2) k_i}$ (where $h_2(u) := -u\ln u - (1 - u)\ln(1 - u)$), and $k_i - j - 1 > 0.792 k_i \ge 1$ give $\Delta(\cG^{(i)})\binom{k_i - 1}{\le j} R_{t-1}^{-(k_i - j - 1)} < C_{\mathrm{scale}}^{-1} e^{-0.29 k_i}$. Summing Lemma~(lem:cliff-switching) over $j < k_i$ and $k_i \ge 142$ ($T < K_{\mathrm{floor}}$) bounds the switching cost by $\frac{10^{-12}}{C_{\mathrm{scale}}\,T} q B_{\rho_{t-1}}(\cH) \le \frac{d_{\mathrm{sw}}}{T} q B_{\rho_{t-1}}(\cH)$.

Averaging over $(A, \ell)$ via Theorem~(thm:outer-tree)(a), Lemma~(lem:thinning)(1)--(2) (using the zero-drift bound $\sum_A \nu_{\gamma_t}(A) D(\cH_A, \rho_t) \le D(\cH, \rho_{t-1})$), $1 < M_*$, and $\alpha_t + \frac{d_{\mathrm{sw}}}{T} = \alpha_{t-1}$ completes the induction for~(eq:backward-cost-ind).

Finally, we bound $U_0(\fs_0)$ by a filtration-free backward survival recursion. Define step-stall weights $w_r := \frac{21}{50} k_r$ in~(a) and $w_r := c_2 K_{\mathrm{floor}} = \frac{1}{8} K_{\mathrm{floor}}$ in~(b) ($0 \le r < s$), and set $\varepsilon_{\mathrm{step}} := e^{-0.07 K_{\mathrm{floor}}}$ in~(a) and $\varepsilon_{\mathrm{step}} := e^{-K_{\mathrm{floor}} / 8}$ in~(b). By Theorem~(thm:outer-tree)(c), the single-step stall weight $p_{\mathrm{stall}}(r)$ for any $F \in \cF_{\mathrm{surv}}^{*,(r)}(A)$ obeys $p_{\mathrm{stall}}(r) < e^{(h_2(0.035) - \frac{2}{3}\cdot 0.965) k_r} < e^{-0.491 k_r}$ in~(a) and $p_{\mathrm{stall}}(r) < e^{(h_2(0.208) - 0.792) k_r} < e^{-0.280 k_r} < e^{-K_{\mathrm{floor}} / 4}$ in~(b), so $e^{w_r} p_{\mathrm{stall}}(r) < \varepsilon_{\mathrm{step}}$ for all $0 \le r < s$ in both regimes.

Put $\Phi_T(\fs, X) := 1$ ($X \in \cG^{> k_s}$) and for $t = T - 1, \dots, 0$,
\begin{equation}
\begin{aligned}
  \Phi_t(\fs, X) \;:=\; \sum_{A \in \cI(\cH)} &\nu_{\gamma_{t+1}}(A) \sum_{\ell \in \cL(\cT(\fs, A))} \pi_\ell\,\ind\bigl[\phi_{\fs, A, \ell}(X) \in \cG_{A, \ell}^{> k_s}\bigr] \\
  &\times \exp\!\Bigl(w_{\bkt(|X|)}\,\ind\bigl[\bkt(|\phi_{\fs, A, \ell}(X)|) = \bkt(|X|)\bigr]\Bigr) \\
  &\times \Phi_{t+1}\bigl(\fs_{A, \ell},\, \phi_{\fs, A, \ell}(X)\bigr).
\end{aligned}
\end{equation}
Backward induction from $T$ to $0$ yields $\Phi_t(\fs, X) \le e^{\varepsilon_{\mathrm{step}}(T - t)}$: factoring out $e^{\varepsilon_{\mathrm{step}}(T - t - 1)}$ and setting $r := \bkt(|X|) < s$, for each $A$ the inner $\ell$-sum is $0$ if $\phi_{\fs, A}^{\mathrm{mid}}(X) = \bot$, at most $\sum_\ell \pi_\ell = 1$ if $|\phi_{\fs, A}^{\mathrm{mid}}(X)| \le k_{r+1}$, and strictly less than $1 + e^{w_r} p_{\mathrm{stall}}(r) < 1 + \varepsilon_{\mathrm{step}} \le e^{\varepsilon_{\mathrm{step}}}$ if $\phi_{\fs, A}^{\mathrm{mid}}(X) \in \cF_{\mathrm{surv}}^{*,(r)}(A)$. Moreover, $\varepsilon_{\mathrm{step}} T < \ln 2$, so $e^{\varepsilon_{\mathrm{step}} T} < 2$ in both~(a) and~(b).

To close~(a), for every surviving edge $F_T \in \cG_T(\omega)^{> k_s}$ its bucket trajectory $0 \le i_0 \le \dots \le i_T \le s - 1$ satisfies Lemma~(lem:abel-stall) at $A = \frac{5}{2}$, giving some $(t_0, j', F_*)$ ($0 \le t_0 < T$, $0 \le j' < s$, $F_* \in \cG_{t_0}(\omega)^{(j')}$) whose subsequent stall weight obeys $W_{t_0 \to T} := \sum_{r = j'}^{s - 1} m_r w_r > \frac{21}{20} k_{j'}\Lambda$. Unfolding~(eq:phi-rec) from $(t_0, j', F_*)$, applying finite-sum Markov's inequality, and summing over all $(t_0, j', F_*)$ via $\sum_{b=1}^k \binom{N_0}{b} < e^{k\Lambda}$ yields $U_0(\fs_0) < 4 K_{\mathrm{floor}} e^{-\frac{1}{20} K_{\mathrm{floor}}\Lambda}/(1 - e^{-\frac{1}{20}\Lambda})$ (which is strictly below $10^{-50}$ whenever $K_{\mathrm{floor}} > 634.15$ and $\Lambda > 12.2614$).

To close~(b), every $F_T \in \cG_T(\omega)^{> k_s}$ is the image of some $E_0 \in \cF^{> k_s}$ that experiences at least $T - (s - 1) = T_{\mathrm{extra}} + 1$ stalls, so unfolding $\Phi_0(\fs_0, E_0) \le e^{\varepsilon_{\mathrm{step}} T} < 2$ gives
\[
  U_0(\fs_0) \;\le\; \sum_{E_0 \in \cF^{> k_s}} e^{-c_2 K_{\mathrm{floor}}(T_{\mathrm{extra}} + 1)}\,\Phi_0(\fs_0, E_0) \;<\; 2\,M_0\,e^{-E_{\mathrm{eff}} - P_{\mathrm{tail}}}.
\]
If $E_{\mathrm{eff}} = \ln M_0$, then $2 M_0 e^{-E_{\mathrm{eff}} - P_{\mathrm{tail}}} = 2 e^{-P_{\mathrm{tail}}}$. If $E_{\mathrm{eff}} < \ln M_0$, then $|\cF| \ge 3$ ($M_0 = |\cF|$), and a maximal vertex-disjoint packing $\cP \subseteq \cF$ satisfies $|\cP| \ge \frac{M_0}{r_0\Delta_0}$. At $\rho_0 \ge \frac{1}{2\Delta_0}$, independence of $\cP$ gives $M_{\rho_0}(\cF) \ge |\cP|\rho_0^{r_0} \ge \frac{M_0}{r_0\Delta_0}(2\Delta_0)^{-r_0} = M_0 e^{-E_{\mathrm{eff}}}$, whence $2 M_0 e^{-E_{\mathrm{eff}} - P_{\mathrm{tail}}} \le 2(\ln 3) e^{-P_{\mathrm{tail}}}\tPsi_0(\cF, \rho_0)$ (using $2(\ln 3) e^{-105} < 10^{-44}$ at $P_{\mathrm{tail}} = 105$). Substituting the bound on $U_0(\fs_0)$ into~(eq:backward-cost-ind) at $t = 0$ proves both parts.

\newpage

### Proof of Theorem~(thm:main-cover
(a))

**Proof (Proof of Theorem~(thm:main-cover)(a)).** 
We first reduce to a single $2$-section connected component. Passing from $(\cF, V_0)$ to $(\cF_0, \Vact(\cF_0))$ preserves both $M_p$ and $\tau_q$. Because the component active vertex sets $\{V_\alpha\}_{\alpha \in \cA}$ are pairwise disjoint, independence of $\{V_p \cap V_\alpha\}_{\alpha \in \cA}$ gives $M_p(\cF_0) = \sum_{\alpha \in \cA} M_p(\cF_{0, \alpha})$.

Likewise, in any minimum-weight cover $\cC \subseteq 2^{\Vact(\cF_0)} \setminus \{\emptyset\}$ of $\cF_0$, every $S \in \cC$ lies inside some $E \in \cF_{0, \alpha}$ and therefore inside $V_\alpha$ (covering no edge in $\cF_{0, \beta}$ for $\beta \neq \alpha$), so partitioning $\cC$ into $\cC_\alpha := \{S \in \cC : S \subseteq V_\alpha\}$ gives $\tau_q(\cF_0) = \sum_{\alpha \in \cA} \tau_q(\cF_{0, \alpha})$.

Because every component $\cF_{0, \alpha}$ satisfies $N_0(\cF_{0, \alpha}) \le N_{\mathrm{cc}}$, $r_0(\cF_{0, \alpha}) \le r_0$, $\Delta_0(\cF_{0, \alpha}) \le \Delta_0$, and $M_0(\cF_{0, \alpha}) \le M_{\mathrm{cc}}$, and every threshold in Theorem~(thm:main-cover)(a)--(b) is nondecreasing in these four parameters, it suffices to prove Theorem~(thm:main-cover)(a) for a single component $(\cF_0, V)$ with $|V| = N_0 = N_{\mathrm{cc}} \ge 2$, $M_0 = M_{\mathrm{cc}}$, $X_0 = X_{\mathrm{cc}}$, and $1 \le r_0 \le N_0$ (the cases $|V| = 0$ and $|V| = 1$ are immediate).

We handle the linear and Harris branches directly. If $p \ge 5\,r_0\,q$, Lemma~(lem:small-edge)(2)(i) at $\rho = p$ closes immediately. If $\min(p, \frac{1}{2\Delta_0}) \ge 900\ln(e r_0 \Delta_0)\,q$ (which holds in particular whenever $p \ge 1{,}800\Delta_0\ln(e r_0 \Delta_0)\,q$), put $p_0 := \min(p, \frac{1}{2\Delta_0})$ and $u_0 := -\ln(1 - p_0) > 0$. By Lemma~(lem:hardcore)(2)--(3) and the 1D Lagrange Mean Value Theorem on $h_{\cF_0}$ over $[\frac{1}{5} u_0, u_0]$, there exists $\rho_0 \in (\frac{1}{5} p_0, p_0) \subset (0, \frac{1}{2\Delta_0})$ satisfying $B_{\rho_0}(\cF_0) \le \frac{5}{4}\frac{M_p(\cF_0)}{-\ln(1 - p)}$ and $L := \rho_0 / q > 180\ln(e r_0 \Delta_0)$. Proposition~(prop:harris-thinning) ($K_{\mathrm{sr}} = 30$, $d_{\mathrm{H}} = \frac{1}{20}$) yields
\[
  \tau_q(\cF_0) \;\le\; M(30)\,\frac{21}{20}\,\frac{5}{4}\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; 1.435\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; \frac{3}{2}\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\]

Assume henceforth that $p < 5\,r_0\,q$, and that either (A) $p \ge 6{,}500(\ln N_0)\ln(e r_0)\,q$ (which forces $5 r_0 > 6{,}500(\ln\max(2, r_0))\ln(e r_0)$, so $N_0 \ge r_0 > 211{,}385$) or (B) $p \ge 20{,}000 X_0 q$ (which forces $5 r_0 > 20{,}000\ln(e r_0)$, so $r_0 > 47{,}034$). Set $p_0 := \min(p, 2/3) \in (0, 2/3]$, $u_0 := -\ln(1 - p_0) > 0$, $t_0 := \sqrt{u_0}$, and $t_1 := \frac{3}{10} t_0$. Applying the Mean Value Theorem directly to $h_{\cF_0}(u)$ would bound only $B_{\rho_0}(\cF_0)$, leaving the worst-case bound $\tD(\cF_0, \rho_0) \le B_{\rho_0}(\cF_0)$ to double the prefactor in $\tPsi_0$ from $1$ to $2$; instead, we differentiate $F(t) := t^{-1} h_{\cF_0}(t^2)$ on $[t_1, t_0]$, whose derivative captures $B + \tD$ directly by Lemma~(lem:hardcore)(2):
\[
  F'(t) \;=\; 2\,B_{1 - e^{-t^2}}(\cF_0) - \frac{h_{\cF_0}(t^2)}{t^2} \;=\; B_{1 - e^{-t^2}}(\cF_0) + \tD(\cF_0, 1 - e^{-t^2}).
\]
Applying the 1D Lagrange Mean Value Theorem to $F$ on $[t_1, t_0]$ yields $t_* \in (t_1, t_0)$ with $\rho_0 := 1 - e^{-t_*^2} \in (1 - (1 - p_0)^{9/100}, p_0) \subset (0, 2/3)$. Since $F(t_1) \ge 0$, $3 \cdot 7^8 > 8^8$ together with concavity of $x \mapsto 1 - (1/3)^x$ on $[0, 1/8]$ gives $\rho_0 > \frac{9}{100} p$, and Lemma~(lem:hardcore)(3) gives
\begin{equation}
\begin{aligned}
  B_{\rho_0}(\cF_0) \;\le\; B_{\rho_0}(\cF_0) + \tD(\cF_0, \rho_0) &\;=\; F'(t_*) \;\le\; \frac{10}{7}\,\frac{M_p(\cF_0)}{-\ln(1 - p)}, \\
  \tPsi_0(\cF_0, \rho_0) &\;\le\; \frac{101}{70}\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \qquad\text{(at } d_{\mathrm{sw}} = \tfrac{1}{100}\text{)},
\end{aligned}
\end{equation}
with $L := \rho_0 / q > 585(\ln N_0)\ln(e r_0) > 95{,}123$ in~(A) and $L > 1{,}800 X_0 > 21{,}165$ in~(B).

We close the remaining subcases via~(eq:mvt-sqrt-a) with $K_{\mathrm{sr}} = 100$, $d_{\mathrm{sw}} = \frac{1}{100}$, $C_{\mathrm{scale}} = 1$, and $P_{\mathrm{tail}} = 105$. If $r_0 \le K_{\mathrm{floor}} = \frac{1}{150} L$, then Lemma~(lem:small-edge)(2)(i) at $\rho = \rho_0$ yields $\tau_q(\cF_0) \le M(100)\frac{10}{7} q \frac{M_p(\cF_0)}{-\ln(1 - p)} < 1.476\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}$. If $M_{\rho_0}(\cF_0) \le \frac{1}{10}$, then $\frac{1}{7} L > 150\ln(e r_0)$ and $\frac{1}{7} L > 3{,}000$ in both~(A) and~(B), so Lemma~(lem:park-pham)(2) at $\eta_m = \frac{1}{7}, \delta_M = \frac{1}{10}$ yields
\[
  \tau_q(\cF_0) \;\le\; \left[\frac{7 + \ln 3}{6}\cdot 10\bigl(e^{1/10} - 1\bigr) + \frac{110\,e^{1/10}}{3{,}000}\right] q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; 1.464\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\]

Assume now that $r_0 > K_{\mathrm{floor}}$ and $M_{\rho_0}(\cF_0) > \frac{1}{10}$, whence $\frac{M_p(\cF_0)}{-\ln(1 - p)} \ge \frac{M_{\rho_0}(\cF_0)}{-\ln(1 - \rho_0)} \ge \frac{1/10}{\ln 3} > 0.091$. In~(A), Proposition~(prop:backward-tree)(a) gives $\tau_q(\cF_0) < 1.490\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}$.

In~(B), if $\rho_0 < \frac{1}{2\Delta_0}$, Proposition~(prop:harris-thinning) at $\rho_0$ ($K_{\mathrm{sr}} = 100$, $d_{\mathrm{H}} = \frac{1}{100}$, using $L > 1{,}800 X_0 \ge 900\ln(e r_0 \Delta_0) > 600\ln(e r_0 \Delta_0)$) gives $\tau_q(\cF_0) \le M(100)\frac{101}{100}\frac{10}{7} q \frac{M_p(\cF_0)}{-\ln(1 - p)} < 1.490\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}$. If $\rho_0 \ge \frac{1}{2\Delta_0}$, Proposition~(prop:backward-tree)(b) gives
\begin{align*}
  \tau_q(\cF_0)
  &\;\le\; \left((M(100) + 10^{-44})\frac{101}{70} + \frac{10^{-44}}{0.091}\right) q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \\
  &\;<\; 1.490\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; \frac{3}{2}\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\end{align*}
Since $-\ln(1 - p) > p$, this establishes~(eq:main-cover-bound).

### Proof of Theorem~(thm:main-cover
(b) and sharpness of \texorpdfstring{$c_* = 1$){c\_* = 1}}

**Proof (Proof of Theorem~(thm:main-cover)(b)).** 
Fix $\varepsilon \in (0, 1/3]$, reduce by the connected-component argument in the proof of part~(a) to a single component $(\cF_0, V)$ ($N_0 = N_{\mathrm{cc}} \ge 2$, $M_0 = M_{\mathrm{cc}}$, $X_0 = X_{\mathrm{cc}}$, $1 \le r_0 \le N_0$), and set $K_{\mathrm{sr}} := \lceil 10\varepsilon^{-1}\ln(e/\varepsilon) \rceil \ge 63 > 30$.

Putting $z := \ln(e/\varepsilon) \ge 1 + \ln 3$, we have $\ln 20 + z + \ln z < 5 z$, so Lemma~(lem:small-edge)(2)(i) gives $\frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}} \le \frac{\varepsilon}{4}\frac{\ln 20 + z + \ln z}{5 z} < \frac{\varepsilon}{4}$ and hence $M(K_{\mathrm{sr}}) < \frac{1}{1 - \varepsilon/4}$. Moreover, $K_{\mathrm{sr}} < 10\varepsilon^{-1} z + 1 < 11\varepsilon^{-1} z$, and since $z = 1 + 2\ln(\varepsilon^{-1/2}) \le 2\varepsilon^{-1/2} - 1$ we also have $K_{\mathrm{sr}} < 20\varepsilon^{-3/2}$.

We first close the linear and Harris branches of~(eq:main-cover-eps-hyp). If $p \ge\allowbreak \lceil 2\varepsilon^{-1}\ln(e/\varepsilon) \rceil r_0 q$, then Lemma~(lem:small-edge)(2)(i) closes immediately. Suppose instead that
\[
  \min\!\left(p,\; \frac{1}{2\Delta_0}\right) \;\ge\; 200\,\varepsilon^{-2}\ln(e/\varepsilon)\,\ln(e r_0 \Delta_0)\,q,
\]
which holds in particular if $p \ge 400\,\varepsilon^{-2}\ln(e/\varepsilon)\,\Delta_0\,\ln(e r_0 \Delta_0)\,q$. Set $p_0 := \min(p, \frac{1}{2\Delta_0})$ and $u_0 := -\ln(1 - p_0) > 0$. Applying the 1D Lagrange Mean Value Theorem to $h_{\cF_0}$ over $[\frac{\varepsilon}{3} u_0, u_0]$ via Lemma~(lem:hardcore)(2)--(3) yields $\rho_0 \in (\frac{\varepsilon}{3} p_0, p_0) \subset (0, \frac{1}{2\Delta_0})$ obeying $B_{\rho_0}(\cF_0) \le \frac{1}{1 - \varepsilon/3}\frac{M_p(\cF_0)}{-\ln(1 - p)}$ and
\[
  L \;:=\; \frac{\rho_0}{q} \;>\; \frac{200}{3}\,\varepsilon^{-1}\ln(e/\varepsilon)\,\ln(e r_0 \Delta_0) \;>\; \max\bigl(180,\; 6 K_{\mathrm{sr}},\; 24\varepsilon^{-1}\bigr)\,\ln(e r_0 \Delta_0),
\]
so Proposition~(prop:harris-thinning) with $d_{\mathrm{H}} := \frac{\varepsilon}{6}$ and $K_{\mathrm{sr}} \ge 63$ gives
\[
  \tau_q(\cF_0) \;\le\; \frac{1 + \varepsilon/6}{(1 - \varepsilon/4)(1 - \varepsilon/3)}\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; \frac{1}{1 - \varepsilon}\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\]

For the remaining two branches of~(eq:main-cover-eps-hyp) ($3{,}000\,\varepsilon^{-4}(\ln N_{\mathrm{cc}})\ln(e r_0)$ and $6{,}000\,\varepsilon^{-4} X_{\mathrm{cc}}$), assume $p < \lceil 2\varepsilon^{-1}\ln(e/\varepsilon)\rceil r_0 q$, which forces $N_0 \ge r_0 > 211{,}385$ in the global branch and $r_0 > 47{,}034$ in the $X_0$ branch. Here the $\varepsilon^{-4}$ scaling arises as the product of $\varepsilon^{-2}$ from extracting $\rho_0 > \frac{\varepsilon^2}{9} p$ via $F(t) = t^{-1} h_{\cF_0}(t^2)$ and $\varepsilon^{-2}$ from absorbing the $\frac{110\,e^{\delta_M}}{\eta_m L}$ tail of Lemma~(lem:park-pham)(2) at $\eta_m = \Theta(\varepsilon)$ into $O(\varepsilon)$.

Set $p_0 := \min(p, 2/3) \in (0, 2/3]$, $u_0 := -\ln(1 - p_0) > 0$, and $t_0 := \sqrt{u_0}$. Keep $\beta = e^{-5/2}$ and $\sigma = \frac{2}{3}$ fixed, and set $\alpha_{\mathrm{cut}} := \frac{\varepsilon}{3}$ (so $\theta_0 := \frac{\varepsilon^2}{9} \le \frac{1}{81} < \frac{1}{8}$ gives $\rho_0 > \theta_0 p$), $d_{\mathrm{sw}} := \frac{\varepsilon}{20}$, $\eta_m := \frac{\varepsilon}{8}$, and $\delta_M := \frac{\varepsilon}{4}$. Applying the 1D Lagrange Mean Value Theorem to $F(t) = t^{-1} h_{\cF_0}(t^2)$ over $[\alpha_{\mathrm{cut}} t_0, t_0]$ yields $\rho_0 \in (\frac{\varepsilon^2}{9} p, p_0) \subset (0, 2/3)$ with $B_{\rho_0}(\cF_0) + \tD(\cF_0, \rho_0) \le \frac{1}{1 - \varepsilon/3}\frac{M_p(\cF_0)}{-\ln(1 - p)}$ and $L := \rho_0 / q$.

If $r_0 \le K_{\mathrm{floor}} := \frac{\sigma}{K_{\mathrm{sr}}} L$, Lemma~(lem:small-edge)(2)(i) ($M(K_{\mathrm{sr}}) < \frac{1}{1 - \varepsilon/4}$) closes immediately. If $M_{\rho_0}(\cF_0) \le \frac{\varepsilon}{4}$, then $\eta_m L \ge 250\ln(e r_0) > 150\ln(e r_0)$ and $\eta_m L > 979\,\varepsilon^{-1}$, so Lemma~(lem:park-pham)(2) yields $\tau_q(\cF_0) < \frac{1}{1 - \varepsilon} q \frac{M_p(\cF_0)}{-\ln(1 - p)}$.

Assume $r_0 > K_{\mathrm{floor}}$ and $M_{\rho_0}(\cF_0) > \frac{\varepsilon}{4}$, so $\frac{M_p(\cF_0)}{-\ln(1 - p)} \ge \frac{M_{\rho_0}(\cF_0)}{-\ln(1 - \rho_0)} \ge \frac{\varepsilon}{4\ln 3}$. In the $X_0$ branch, if $\rho_0 < \frac{1}{2\Delta_0}$, Proposition~(prop:harris-thinning) at $\rho_0$ with $(K_{\mathrm{sr}}, d_{\mathrm{sw}})$ (using $L > \frac{1{,}000}{3}\varepsilon^{-2}\ln(e r_0\Delta_0) > \max(180, 6 K_{\mathrm{sr}}, 80\varepsilon^{-1})\ln(e r_0\Delta_0)$) closes directly.

Otherwise ($\rho_0 \ge \frac{1}{2\Delta_0}$ in the $X_0$ branch, or the global branch), put $C_{\mathrm{scale}} := \frac{1}{9\varepsilon^2} \ge 1$, so $d_{\mathrm{sw}} = \frac{\varepsilon}{20} > 9\cdot 10^{-12}\varepsilon^2 = 10^{-12} / C_{\mathrm{scale}} > 10^{-14} / C_{\mathrm{scale}}$.

In the global branch, $\Lambda := \ln N_0 > 12.26$ and $\ln(e r_0) > 13.26$, so $L > 3{,}000\,C_{\mathrm{scale}}\,\Lambda\ln(e r_0)$; combining this with $K_{\mathrm{sr}} < 11\varepsilon^{-1} z$ and $K_{\mathrm{sr}} < 20\varepsilon^{-3/2}$ yields
\[
  K_{\mathrm{floor}} \;>\; \frac{2{,}000}{99}\,\frac{\varepsilon^{-1}}{\ln(e/\varepsilon)}\,\Lambda\ln(e r_0)
  \qquad\text{and}\qquad
  K_{\mathrm{floor}} \;>\; 11\,\varepsilon^{-1/2}\,\Lambda\ln(e r_0) \;>\; \frac{39}{10}\,\Lambda\ln(e r_0).
\]
Setting $w := \frac{1}{20} K_{\mathrm{floor}}\Lambda > 1{,}096\,\varepsilon^{-1/2} > 1{,}898$ (so $2\ln(1/\varepsilon) < 4\varepsilon^{-1/2}$ and $\frac{1}{2} w - 2\ln(1/\varepsilon) > 940$), all hypotheses of Proposition~(prop:backward-tree)(a) hold (since $L > 585\,C_{\mathrm{scale}}\,\Lambda\ln(e r_0)$), yielding $\tau_q(\cF_0) \le M(K_{\mathrm{sr}})\,q\,\tPsi_0(\cF_0, \rho_0) + \frac{4 K_{\mathrm{floor}} e^{-w}}{1 - e^{-\Lambda/20}}\,q$, whose additive tail is strictly below
\[
  15\,w\,e^{-w}\,q \;<\; e^{-940}\varepsilon^2\,q \;<\; 10^{-40}\varepsilon\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\]

In the $X_0$ branch ($X_0 > 11.758$, $\rho_0 \ge \frac{1}{2\Delta_0}$), we have $L > 6{,}000\,C_{\mathrm{scale}}\,X_0$, while $K_{\mathrm{sr}} < 11\varepsilon^{-1} z$ and $K_{\mathrm{sr}} < 20\varepsilon^{-3/2}$ yield
\[
  K_{\mathrm{floor}} \;>\; \frac{4{,}000}{99}\,\frac{\varepsilon^{-1}}{\ln(e/\varepsilon)}\,X_0
  \qquad\text{and}\qquad
  K_{\mathrm{floor}} \;>\; 22\,\varepsilon^{-1/2}\,X_0 \;>\; 258\,\varepsilon^{-1/2} \;>\; 12\,X_0.
\]
Setting $P_{\mathrm{tail}} := 110 + 2\ln(1/\varepsilon) \ge 105$ obeys $P_{\mathrm{tail}} < 68\varepsilon^{-1/2} < K_{\mathrm{floor}}$ uniformly on $(0, 1/3]$. Since $L > 1{,}800\,C_{\mathrm{scale}}\,X_0$, all hypotheses of Proposition~(prop:backward-tree)(b) hold; in its bound $\tau_q(\cF_0) \le M(K_{\mathrm{sr}})\,q\,\tPsi_0(\cF_0, \rho_0) + 2(\ln 3)\,e^{-P_{\mathrm{tail}}}\,q\,\tPsi_0(\cF_0, \rho_0) + 2\,e^{-P_{\mathrm{tail}}}\,q$, the two $e^{-P_{\mathrm{tail}}} = e^{-110}\varepsilon^2$ residual terms (using $\tPsi_0(\cF_0, \rho_0) < 2\frac{M_p(\cF_0)}{-\ln(1 - p)}$ and $1 \le \frac{4\ln 3}{\varepsilon}\frac{M_p(\cF_0)}{-\ln(1 - p)}$) sum to at most
\[
  \bigl(4(\ln 3)\,e^{-110}\varepsilon^2 + 8(\ln 3)\,e^{-110}\varepsilon\bigr)\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; 10^{-40}\varepsilon\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)}.
\]

Therefore, in both branches,
\[
  \tau_q(\cF_0) \;\le\; \left(\frac{1 + \varepsilon/20}{(1 - \varepsilon/4)(1 - \varepsilon/3)} + 10^{-40}\varepsilon\right) q\,\frac{M_p(\cF_0)}{-\ln(1 - p)} \;<\; \frac{1}{1 - \varepsilon}\,q\,\frac{M_p(\cF_0)}{-\ln(1 - p)},
\]
establishing~(eq:main-cover-eps-bound). Sharpness of $c_* = 1$ is immediate for singletons $\cF = \{\{v_1\}\}$ and follows for $K_{b, \dots, b}^{(a)}$ ($a \ge 2$) at $q = 1 / b$ from $M_p(K_{b, \dots, b}^{(a)}) = -\ln(1 - (1 - (1 - p)^b)^a) = (1 - o(1)) b(-\ln(1 - p))$ as $p / (q\ln a) \to \infty$ while $\tau_q(K_{b, \dots, b}^{(a)}) = q b = 1$.

## Spanning \texorpdfstring{$1$
{1}-Density Universality and Complete \texorpdfstring{$K_r$}{Kr}-Free Classification}

### Proof of Theorem~(thm:spanning
(a) via pre-embedding and fragment covers)

This subsection is the sole place in the paper that invokes an external preprint, namely Lemmas~2.9 and~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26}. Fix $\Delta \ge 2$, $\lambda \ge 1$, and $\varepsilon > 0$, and let $\cU_n(\Delta, \lambda)$ be the set of all simple graphs $H$ on $[n]$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$.

**Proof (Proof of Theorem~(thm:spanning)(a)).** 
We first normalize the edge density so that $p_1(n) \to 0$ and all standing hypotheses of~\cite{CMMR26} hold even when $\varepsilon \ge 1$ or $\lambda > 2$. Put $\varepsilon_0 := \min\bigl(\varepsilon, \frac{1}{2\lambda}\bigr) > 0$, so $-\frac{1}{\lambda} + \varepsilon_0 \le -\frac{1}{2\lambda} < 0$, and set $p_*(n) := n^{-1/\lambda + \varepsilon_0} \in (0, 1)$ for $n \ge 2$. Edgewise monotone coupling $G(n, p_*(n)) \subseteq G(n, p(n))$ reduces the theorem to $G(n, p_*(n))$. Set
\[
  p_1(n) \;:=\; 1 - \sqrt{1 - p_*(n)} \;=\; \frac{p_*(n)}{1 + \sqrt{1 - p_*(n)}} \;\in\; \left(\frac{1}{2}\,p_*(n),\; p_*(n)\right),
\]
and sample independent $G_1, G_2 \sim G(n, p_1(n))$ on $[n]$, so that $G_1 \cup G_2 \sim G(n, p_*(n))$ identically and $p_1(n) \le n^{-1/(2\lambda)} \to 0$.

Now choose $\varepsilon' := \frac{\varepsilon_0}{10} \in (0, \frac{1}{20}] \subset (0, 1]$, $\omega := n^{\varepsilon'}$, $m := n$, and $\delta := \omega^{-1} = n^{-\varepsilon'} \to 0$. For all $n \ge 2^{1/\varepsilon'}$, we have $\frac{1}{2} n^{\varepsilon'} \ge 1$ and hence $p_1(n) \ge n^{-1/\lambda + 9\varepsilon'}$. Every $H \in \cU_n(\Delta, \lambda)$ and every subgraph $F \subseteq H$ with $e(F) \ge 1$ satisfy $v(F) \ge 1 + e(F)/\lambda$ by~(eq:densities), so
\begin{equation}
  n^{v(F)} p_1(n)^{e(F)} \;\ge\; n^{1 + e(F)/\lambda}\cdot n^{(-1/\lambda + 9\varepsilon') e(F)} \;=\; \omega^{9 e(F)} n \;\ge\; \omega^{8 e(F)} m.
\end{equation}
By~(eq:cmmr-density), $\cU_n(\Delta, \lambda) \subseteq \cH(\Delta, \varepsilon', p_1, m)$ of~\cite[Definition~2.4]{CMMR26}. Hence Lemma~2.9 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} yields $\Prb_{G_1}(\cE_{\mathrm{good}}) = 1 - o(1)$, where $\cE_{\mathrm{good}}$ is the event that $G_1$ is $(\delta n, m)$-good for every $H \in \cH(\Delta, \varepsilon', p_1, m)$.

Fix $G_1 \in \cE_{\mathrm{good}}$ for sufficiently large $n \ge \max(3, \Delta + 1)$ and fix $H \in \cU_n(\Delta, \lambda)$. On $V_0 := E(K_n)$, define the fragment hypergraph $\cF_H(G_1) := \{E(H') \setminus E(G_1) : H' \subseteq K_n,\; H' \cong H\}$. If $H \subseteq G_1$, then $\Prb_{G_2}(H \not\subseteq G_1 \cup G_2 \mid G_1) = 0$. Otherwise $\emptyset \notin \cF_H(G_1) \neq \emptyset$ satisfies $N_{\mathrm{cc}} \le N_0 \le \binom{n}{2} < n^2$ and $r_0 \le e(H) < n^2$.

By Lemma~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} at $q := \omega^{-6} p_1(n) > 0$, we have $\tau_q(\cF_H(G_1)) \ge \delta m = n^{1 - \varepsilon'}$. Since $(\ln N_{\mathrm{cc}})\ln(e r_0) < 6(\ln n)^2$, for all sufficiently large $n$ we have $p_1(n) / q = n^{6\varepsilon'} \ge 6{,}500(\ln N_{\mathrm{cc}})\ln(e r_0)$, so Theorem~(thm:main-cover)(a) gives
\begin{equation}
  M_{p_1(n)}\bigl(\cF_H(G_1)\bigr) \;\ge\; \frac{2\,p_1(n)}{3\,q}\,\tau_q\bigl(\cF_H(G_1)\bigr) \;\ge\; \frac{2}{3}\,n^{1 + \varepsilon_0 / 2}.
\end{equation}
Because $|\cU_n(\Delta, \lambda)| \le \sum_{e=0}^{\lfloor \Delta n / 2 \rfloor} \binom{\binom{n}{2}}{e} \le \exp((\Delta + 1) n \ln n)$, union-bounding~(eq:cmmr-cover) on $\cE_{\mathrm{good}}$ gives
\begin{align*}
  \Prb\bigl(\exists H \in \cU_n(\Delta, \lambda),\; H \not\subseteq G(n, p_*(n))\bigr)
  &\;\le\; \Prb(\cE_{\mathrm{good}}^c) + \exp\!\left((\Delta + 1)n\ln n - \frac{2}{3}\,n^{1 + \varepsilon_0 / 2}\right) \\
  &\;=\; o(1). \qedhere
\end{align*}

### First-moment necessity and bounded-degree / bipartite thresholds

For any fixed simple graph $F$ with $v := v(F) \ge 2$, $e := e(F) \ge 1$, and $\lambda_F := \frac{e}{v - 1}$, letting $H_n$ ($n \ge v$) consist of $t_n := \lfloor n / v \rfloor \ge \frac{n}{2v}$ vertex-disjoint copies of $F$ plus $n - v t_n$ isolated vertices and letting $X_F$ count the labeled copies of $F$ in $G(n, p)$ ($\Ex[X_F] = (n)_v p^e \le n^v p^e$), Markov's inequality on $\{X_F \ge t_n\}$ gives
\begin{equation}
  \Prb\bigl(H_n \subseteq G(n, p)\bigr) \;\le\; \frac{\Ex[X_F]}{t_n} \;\le\; 2v\bigl(n^{1/\lambda_F} p\bigr)^e \;=\; o(1) \qquad (p \ll n^{-1/\lambda_F}).
\end{equation}

**Proof (Proof of Theorem~(thm:spanning)(b)(i)--(ii)).** 
For~(i), every subgraph $F \subseteq H$ with $v := v(F) \ge 2$ and $\Delta(F) \le \Delta$ obeys $e(F) \le \binom{v}{2} \le \frac{\Delta + 1}{2}(v - 1)$ if $v \le \Delta + 1$, and $e(F) \le \frac{\Delta}{2} v \le \frac{\Delta + 1}{2}(v - 1)$ if $v \ge \Delta + 1$. Applying Theorem~(thm:spanning)(a) at $\lambda = \frac{\Delta + 1}{2}$ and~(eq:first-moment) to $F = K_{\Delta + 1}$ proves~(i).

For~(ii), if $F \subseteq H$ is bipartite with $v := v(F) \ge 2$ and $\Delta(F) \le \Delta$, then for $2 \le v \le 2\Delta$, Mantel's theorem gives $e(F) \le v^2/4$ and $4\Delta^2(v - 1) - (2\Delta - 1)v^2 = (2\Delta - v)((2\Delta - 1)v - 2\Delta) \ge 0$ yields $\frac{e(F)}{v - 1} \le \frac{\Delta^2}{2\Delta - 1}$; for $v \ge 2\Delta$, $\frac{e(F)}{v - 1} \le \frac{\Delta v}{2(v - 1)} \le \frac{\Delta^2}{2\Delta - 1}$. Applying Theorem~(thm:spanning)(a) at $\lambda = \frac{\Delta^2}{2\Delta - 1}$ and~(eq:first-moment) to $F = K_{\Delta, \Delta}$ proves~(ii).

### Complete exact \texorpdfstring{$K_r$
{Kr}-free \texorpdfstring{$1$}{1}-density classification}

Fix integers $r \ge 3$ ($s := r - 1 \ge 2$) and $\Delta \ge 2$. Writing $v = s q_v + a$ ($q_v \ge 0$, $0 \le a \le s - 1$), the $s$-partite Tur\'an graph $T(v, s)$ satisfies $t_s(v) = \frac{(s - 1) v^2 - a(s - a)}{2 s}$ and $t_s(v + 1) - t_s(v) = v - q_v = \frac{(s - 1) v + a}{s}$.

Tur\'an's theorem and handshaking yield the upper bound $\lamKr(r, \Delta) \le\allowbreak \lamTur(r, \Delta)$. Attaining $\lamTur(r, \Delta)$ at $v_{\mathrm{T}} := v_{\mathrm{T}}(r, \Delta)$ requires a $\Delta$-regular $K_r$-free graph on $v_{\mathrm{T}}$ vertices whose complement is $(v_{\mathrm{T}} - 1 - \Delta)$-regular with independence number at most $s$. Across all $(r, \Delta)$ outside the exceptional family $\cE$ of~(eq:exceptional-set), explicit complement and $s$-partite constructions achieve $\lamTur(r, \Delta)$. Precisely on $\cE$, closed-neighborhood pigeonhole on the complement forces a $q$-regular triangle-free graph on $2q + 1$ vertices ($q = 2m \ge 4$), which is impossible for $q \ge 3$ (Figure~(fig:kr-lattice)).

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[scale=0.62, >=Stealth]
  \draw[->] (2.3,1.5) -- (8.0,1.5) node[right, font=\footnotesize] {$r$};
  \draw[->] (2.3,1.5) -- (2.3,16.8) node[above, font=\footnotesize] {$\Delta$};
  \foreach \r in {3,4,5,6,7} {
    \draw[gray!25, very thin] (\r,2) -- (\r,16);
    \node[below, font=\scriptsize] at (\r,1.5) {$\r$};
  }
  \foreach \d in {2,4,6,8,10,12,14,16} {
    \draw[gray!25, very thin] (3,\d) -- (7,\d);
    \node[left, font=\scriptsize] at (2.3,\d) {$\d$};
  }
  
  \foreach \r in {3,4,5,6,7} {
    \foreach \d in {2,...,16} {
      \fill[blue!45!black] (\r,\d) circle (2.2pt);
    }
  }
  
  \draw[red!70!black, dashed, thick] (4,9) -- (5,14) -- (5.4,16);
  
  \draw[red!70!black, dotted, thick] (4,13) -- (4.43,16);
  
  \foreach \pt in {(4,9),(4,13),(5,14)} {
    \fill[red!75!black] \pt circle (4.2pt);
    \draw[red!75!black, thick] \pt circle (6.5pt);
  }
  
  \draw[red!65!black, thin] (5.16,14.18) -- (5.45,14.5) -- (7.7,14.5);
  \node[right, font=\scriptsize, red!70!black] at (7.7,14.5) {$(5,14)\;(m=2)$};
  \draw[red!65!black, thin] (4.16,12.82) -- (4.45,12.5) -- (7.7,12.5);
  \node[right, font=\scriptsize, red!70!black] at (7.7,12.5) {$(4,13)\;(m=3)$};
  \draw[red!65!black, thin] (4.16,9.18) -- (4.45,9.5) -- (7.7,9.5);
  \node[right, font=\scriptsize, red!70!black] at (7.7,9.5) {$(4,9):\ \frac{24}{5} < \frac{63}{13}$};

  
  \fill[blue!45!black] (8.0,7.5) circle (2.5pt);
  \node[right, font=\footnotesize] at (8.3,7.5) {$\lamKr(r,\Delta) = \lamTur(r,\Delta)$};
  \fill[red!75!black] (8.0,6.0) circle (4pt);
  \draw[red!75!black, thick] (8.0,6.0) circle (6pt);
  \node[right, font=\footnotesize] at (8.3,6.0) {$(r,\Delta) \in \cE$: strict gap $\lamKr < \lamTur$};
  \node[right, font=\scriptsize, text width=6.1cm, align=left] at (7.9,3.8) {Rays $\Delta = (r-2)(2m+1)-1$ ($m \ge 2$, $r \ge 4$): complement residual $G'$ forces an infeasible $q$-regular triangle-free $(2q+1)$-vertex subgraph $H' = \overline{G'}$ ($q = 2m \ge 4$).};
\end{tikzpicture}
\caption{The $(r, \Delta)$ lattice of exact $K_r$-free bounded-degree $1$-densities (Theorem~(thm:spanning)(b)(iii)). Filled blue dots attain the Tur\'an ceiling $\lamTur(r, \Delta)$; circled red dots mark the exact exceptional family $\cE$ of~(eq:exceptional-set), beginning at $(4, 9)$.}
\end{figure}

**Proof (Proof of Theorem~(thm:spanning)(b)(iii)).** 
We first establish monotonicity of the Tur\'an density ratio $t_s(v)/(v - 1)$ for $v \ge 2$. Writing $v = s q_v + a$ ($0 \le a \le s - 1$), expanding gives
\begin{equation}
  2s\bigl[t_s(v + 1)(v - 1) - t_s(v) v\bigr] \;=\; v\bigl[(s - 1)(v - 2) + 2a\bigr] + a(s - a - 2).
\end{equation}
The right-hand side of~(eq:turan-mono) is nonnegative for $0 \le a \le s - 2$ and equals $(s - 1)(v^2 - 1) > 0$ for $a = s - 1$. Thus $\frac{t_s(v + 1)}{v} \ge \frac{t_s(v)}{v - 1}$ for all $v \ge 2$, strictly when $a = s - 1$.

Next we identify the unique maximizer $v_{\mathrm{T}}(r, \Delta)$ and closed form for $\lamTur(r, \Delta)$. Set $g(v) := \frac{\min(t_s(v), \lfloor \Delta v / 2 \rfloor)}{v - 1}$ and $v_0 := \lceil \frac{s\Delta}{s - 1} \rceil$. Always $2 \mid \Delta v_{\mathrm{T}}$ (if $2 \nmid \Delta v_0$, both $\Delta$ and $v_0$ are odd, so $v_{\mathrm{T}} = v_0 + 1$ is even).

If $\Delta \le s - 1$, then $v_{\mathrm{T}} = v_0 = \Delta + 1$ with $t_s(\Delta + 1) = \binom{\Delta + 1}{2} = \frac{\Delta(\Delta + 1)}{2}$, and $g(v) < \frac{\Delta + 1}{2} = g(v_{\mathrm{T}})$ for every $v \neq \Delta + 1$. If $\Delta \ge s$ and $(s - 1) \mid \Delta$, write $\Delta = (s - 1)q$ ($q \ge 2$); then $v_{\mathrm{T}} = v_0 = s q$ (since $2 \mid s(s - 1)$), $T(s q, s)$ is $\Delta$-regular, and~(eq:turan-mono) (strict at $s q - 1$) together with $\frac{\Delta v}{2(v - 1)} < g(s q)$ for $v > s q$ shows $v_{\mathrm{T}} = s q$ is the strict unique maximizer.

In the remaining case $\Delta \ge s$ with $(s - 1) \nmid \Delta$, we have $s \ge 3$ and $\Delta = (s - 1)q + b$ ($q \ge 1$, $1 \le b \le s - 2$). Put $k := s - 1 - b \in \{1, \dots, s - 2\}$, so $\Delta = (s - 1)(q + 1) - k$, $v_- := s q + b = \Delta + q$, and $v_0 = v_- + 1 = s(q + 1) - k = \Delta + q + 1 > \Delta$. In $T(v_0, s)$ ($b + 1$ parts of size $q + 1$ and $k$ parts of size $q$), $2 t_s(v_0) = \Delta v_0 + k q > \Delta v_0$, and for $v \ge v_0$, $t_s(v + 1) - t_s(v) \ge v_0 - q = \Delta + 1 > \lfloor \Delta(v + 1)/2 \rfloor - \lfloor \Delta v / 2 \rfloor$, so $g(v) = \frac{\lfloor \Delta v / 2 \rfloor}{v - 1}$ for all $v \ge v_0$.

If $2 \nmid \Delta v_0$, then $\frac{\Delta(v_0 + 1)}{2 v_0} - \frac{\Delta v_0 - 1}{2(v_0 - 1)} = \frac{v_0 - \Delta}{2 v_0(v_0 - 1)} > 0$; for $v > v_{\mathrm{T}}$, $g(v) < g(v_{\mathrm{T}})$. On $2 \le v \le v_-$,~(eq:turan-mono) gives $g(v) \le \frac{t_s(v_-)}{v_- - 1}$ with $2 t_s(v_-) = \Delta v_- - b(q + 1)$ ($b(q + 1) \ge 2$). Since $v_- > \Delta$, both differences
\[
  \frac{\Delta(v_- + 1)}{v_-} - \frac{2 t_s(v_-)}{v_- - 1} = \frac{b(q + 1)v_- - \Delta}{v_-(v_- - 1)},
  \qquad
  \frac{\Delta(v_- + 2)}{v_- + 1} - \frac{2 t_s(v_-)}{v_- - 1} = \frac{b(q + 1)(v_- + 1) - 2\Delta}{(v_- + 1)(v_- - 1)}
\]
are strictly positive. Hence $v_{\mathrm{T}}$ is the strict unique maximizer of $g$, and $v_{\mathrm{T}} \ge \frac{s\Delta}{s - 1}$ gives $\lamTur(r, \Delta) = \frac{\Delta v_{\mathrm{T}}}{2(v_{\mathrm{T}} - 1)} \le \frac{s\Delta^2}{2(s\Delta - s + 1)}$.

We now construct explicit $\Delta$-regular $K_r$-free graphs attaining $\lamTur(r, \Delta)$ for every $(r, \Delta) \notin \cE$. A $v$-vertex graph $F$ is $K_r$-free and $\Delta$-regular if and only if $G := \overline{F}$ is $(v - 1 - \Delta)$-regular with $\alpha(G) \le s$. Note that any balanced complete $p$-partite graph $K_{L, \dots, L}$ ($p \ge 2$ parts of size $L$, $2 \mid p L$) admits a $1$-factor: pair the parts with perfect matchings when $2 \mid p$, and when $2 \nmid p$ ($p \ge 3$, $2 \mid L$), split three parts into halves of size $L/2$ in a $3$-cycle of matchings and pair the remaining $p - 3$ parts.

When $\Delta \le s - 1$, take $F = K_{\Delta + 1}$; when $(s - 1) \mid \Delta$, take $F = T(s q, s)$ (covering all $r = 3$). In the remaining case $\Delta = (s - 1)(q + 1) - k$ ($q \ge 1$, $1 \le k \le s - 2$), we have $v_0 - \Delta = q + 1$: if $2 \mid q$, then $2 \mid \Delta v_0$ ($v_{\mathrm{T}} = v_0$, complement degree $d' = q$); if $2 \nmid q$, then $\Delta \equiv v_0 \equiv k \pmod 2$, so $v_{\mathrm{T}} = v_0$ and $d' = q$ when $2 \mid k$, whereas $v_{\mathrm{T}} = v_0 + 1 = s(q + 1) - (k - 1)$ when $2 \nmid k$.

We exhaust the five subcases outside $\cE$. When $q = 1$: if $2 \mid k$, take $G = \frac{v_0}{2} K_2$ ($1$-regular, $\alpha = s - k/2 < s$); if $2 \nmid k$, then $v_{\mathrm{T}} = 2s - (k - 1) \ge 6$ is even ($d' = 2$), so take $G = C_{v_{\mathrm{T}}}$ ($\alpha = s - \frac{k - 1}{2} \le s$). When $q = 2$, $v_{\mathrm{T}} = v_0 = 3s - k$ and $d' = 2$; take $G = (s - k) C_3 \sqcup C_{2k}$ if $k \ge 2$, or $G = (s - 2) C_3 \sqcup C_5$ if $k = 1$ ($\alpha = s$, giving $\overline{C_5 \sqcup C_3}$ at $(4, 5)$).

When $q \ge 3$ and $2 \mid k$ ($k = 2\ell$, $1 \le \ell \le \lfloor (s - 2)/2 \rfloor$), we have $v_{\mathrm{T}} = v_0 = s(q + 1) - 2\ell$ and $d' = q$. For a perfect matching $M$ of $K_{q, q}$, $H_2 := \overline{K_{q, q} - M}$ is $q$-regular on $2q$ vertices with $\alpha(H_2) = \omega(K_{q, q} - M) = 2$; take $G = (s - 2\ell) K_{q + 1} \sqcup \ell H_2$ ($s - 2\ell \ge 2$, $\alpha = s$).

When $q \ge 3$ is odd and $2 \nmid k$ ($t := k - 1 \in \{0, 2, \dots, s - 3\}$ even), we have $v_{\mathrm{T}} = v_0 + 1 = s(q + 1) - t$. In $T(v_{\mathrm{T}}, s)$, $s - t \ge 3$ parts have even size $q + 1$ (degree $\Delta + 1$) and $t$ parts have size $q \ge 3$ (degree $\Delta + 2$); delete a $1$-factor across the $s - t$ large parts and a $2q$-cycle between each of the $t/2$ pairs of small parts to obtain a $\Delta$-regular $s$-partite $F \subseteq T(v_{\mathrm{T}}, s)$.

When $q \ge 4$ is even and $k \ge 3$ is odd ($k = 3 + 2\ell$, $s \ge 5$), we have $v_{\mathrm{T}} = v_0 = s(q + 1) - 3 - 2\ell$ and $d' = q$. Deleting a $1$-factor $M_3$ from $K_{q, q, q}$ ($2 \mid q$) yields a $(2q - 1)$-regular $3$-partite $F_3$, so $H_3 := \overline{F_3}$ is $q$-regular on $3q$ vertices with $\alpha(H_3) \le 3$; take $G = (s - 3 - 2\ell) K_{q + 1} \sqcup H_3 \sqcup \ell H_2$ ($\alpha \le s$). These five subcases exhaust every $(r, \Delta) \notin \cE$; the sole remaining pairs have $q = 2m \ge 4$ even and $k = 1$, which is precisely $\cE$.

Next we prove that for every $(r, \Delta) \in \cE$ ($s \ge 3$, $q = 2m \ge 4$, $\Delta = (s - 1)(q + 1) - 1$, $v_{\mathrm{T}} = v_0 = s(q + 1) - 1$), every $K_r$-free graph $F$ on $v_0$ vertices with $\Delta(F) \le \Delta$ obeys
\begin{equation}
  e(F) \;\le\; \frac{\Delta v_0}{2} - 1.
\end{equation}
Suppose for contradiction that $e(F) = \frac{\Delta v_0}{2}$. By handshaking, $F$ is $\Delta$-regular, so $G := \overline{F}$ is $q$-regular on $s(q + 1) - 1$ vertices with $\alpha(G) \le s$.

Let $I = \{x_1, \dots, x_t\}$ be a maximum independent set of $G$ ($t = \alpha(G) \le s$), and set $B_i := \{x_i\} \cup N_G(x_i)$ ($|B_i| = q + 1$). Maximality of $I$ implies $V(G) = \bigcup_{i=1}^t B_i$, forcing $t = s$ and $\sum_{i=1}^s |B_i| = |V(G)| + 1$. After relabeling, $B_3, \dots, B_s$ are pairwise disjoint and disjoint from $B_1 \cup B_2$. Since $\alpha(G) = s$, no two vertices of $N_G(x_i)$ ($i \ge 3$) can be nonadjacent, so each $B_i \cong K_{q + 1}$ ($i \ge 3$) is a $q$-regular component of $G$. Deleting $B_3 \sqcup \dots \sqcup B_s$ leaves a $q$-regular graph $G'$ on $2q + 1$ vertices with $\alpha(G') \le 2$, so $H' := \overline{G'}$ is a $q$-regular triangle-free graph on $2q + 1$ vertices.

Pick any edge $a b \in E(H')$. Triangle-freeness makes $N_{H'}(a)$ and $N_{H'}(b)$ disjoint independent $q$-sets, leaving $\{z\} = V(H') \setminus (N_{H'}(a) \sqcup N_{H'}(b))$. Putting $U_a := N_{H'}(a) \setminus \{b\}$ and $U_b := N_{H'}(b) \setminus \{a\}$ (each of size $q - 1$), all $q$ neighbors of $z$ lie in $U_a \sqcup U_b$, so $d_a := |N_{H'}(z) \cap U_a| \ge 1$ and $d_b := |N_{H'}(z) \cap U_b| \ge 1$ satisfy $d_a + d_b = q$. Any $u^* \in N_{H'}(z) \cap U_a$ avoids $N_{H'}(a)$ (triangle-free with $a$) and $N_{H'}(z) \cap U_b$ (triangle-free with $z$), so its $q - 2$ neighbors outside $\{a, z\}$ lie in $U_b \setminus N_{H'}(z)$, forcing $q - 2 \le (q - 1) - d_b$ and hence $d_b \le 1$. Symmetrically $d_a \le 1$, giving $q = d_a + d_b \le 2$, contradicting $q \ge 4$ and proving~(eq:kr-exceptional-drop).

Finally, we determine the exact closed form, unique maximizer $v^*$, and explicit attainment on $\cE$. Fix $(r, \Delta) \in \cE$ ($s \ge 3$, $m \ge 2$, $\Delta = (s - 1)(2m + 1) - 1$, $v_0 = s(2m + 1) - 1$, $v_- = v_0 - 1$). Here $v^* = s(2m + 1) = v_0 + 1$ if $2 \mid s$ ($2 \mid \Delta$) and $v^* = s(2m + 1) + 1 = v_0 + 2$ if $2 \nmid s$ ($2 \nmid \Delta(v_0 + 1)$), with $2 \mid \Delta v^*$ and $v^* \le 2\Delta$. For $v > v^*$, $\frac{\lfloor \Delta v / 2 \rfloor}{v - 1} < \frac{\Delta v^*}{2(v^* - 1)}$. When $2 \nmid s$, at $v = v_0 + 1$ we have $\frac{\Delta(v_0 + 2)}{2(v_0 + 1)} - \frac{\Delta(v_0 + 1) - 1}{2 v_0} = \frac{2m + 2}{2 v_0(v_0 + 1)} > 0$. At $v = v_0$,~(eq:kr-exceptional-drop) gives $e(F) \le \frac{\Delta v_0 - 2}{2}$ and
\[
  \frac{\Delta v^*}{2(v^* - 1)} - \frac{\Delta v_0 - 2}{2(v_0 - 1)} \;\ge\; \frac{\Delta(v_0 + 2)}{2(v_0 + 1)} - \frac{\Delta v_0 - 2}{2(v_0 - 1)} \;=\; \frac{2m + 2}{(v_0 + 1)(v_0 - 1)} \;>\; 0.
\]
On $2 \le v \le v_-$,~(eq:turan-mono) gives $\frac{e(F)}{v - 1} \le \frac{t_s(v_-)}{v_- - 1}$ with $2 t_s(v_-) = \Delta v_- - (s - 2)(2m + 1)$, and
\begin{align*}
  2(v_- - 1)(v_- + 2)\left(\frac{\Delta(v_- + 3)}{2(v_- + 2)} - \frac{t_s(v_-)}{v_- - 1}\right)
  &\;=\; (s - 2)s(2m + 1)^2 - 3\Delta \\*
  &\;\ge\; 3(2m + 1)^2 - 3(4m + 1) \;=\; 12 m^2 \;>\; 0.
\end{align*}

For attainment on $\cE$: if $2 \mid s$, delete a $1$-factor from $T(s(2m + 1), s)$; if $2 \nmid s$, $T(s(2m + 1) + 1, s)$ has one part $A = \{a_0, \dots, a_{2m + 1}\}$ of degree $\Delta + 1$ and $(s - 1)/2$ pairs $(B_t, C_t)$ of size $2m + 1$ and degree $\Delta + 2$; write $B_1 = \{b_0, \dots, b_{2m}\}$ and $C_1 = \{c_0, \dots, c_{2m}\}$. Deleting the $5m + 3$ edges
\begin{align*}
  &\{a_i b_i,\, a_{m + 1 + i} c_i,\, b_i c_i : 0 \le i \le m\} \\
  &\qquad\sqcup \{b_{m + 1 + j} c_{m + 1 + j},\, b_{m + 1 + j} c_{m + 1 + ((j + 1) \bmod m)} : 0 \le j \le m - 1\}
\end{align*}
(simple because $m \ge 2$) from $(A, B_1, C_1)$ together with a $(4m + 2)$-cycle between each pair $(B_t, C_t)$ ($t \ge 2$) produces a $\Delta$-regular $s$-partite graph $F_{r, \Delta}^*$ on $v^*$ vertices, establishing~(eq:kr-free-bounds). Checking~(eq:k4-closed-form) at $r = 4$ ($s = 3$) and applying Theorem~(thm:spanning)(a) and~(eq:first-moment) to $F_{r, \Delta}^*$ completes the proof.

## Self-Contained Rainbow and Uncoloured Hypergraph Universality

This section proves Corollary~(cor:hypergraph-univ) completely from first principles on top of Theorem~(thm:main-cover)(a). To handle all palette sizes $Q \ge Q_0$ simultaneously and reduce randomly coloured avoidance to independent product sampling on $\binom{U}{k} \times [Q_0]$, Subsection~(subsec:hybrid-palette) combines palette-folding, continuous birthday separation, and fibrewise Bernoulli domination. Subsection~(subsec:master-cover) then lower-bounds $\tau_{q_{\mathrm{col}}}$ for the rainbow copy hypergraph $\cF_{H, Q}^{\rbw}(V_{\mathrm{host}})$ (Theorem~(thm:master-cover)) via a two-space product swap-bijection local lemma proved in Subsection~(subsec:prod-swap), where $\Omega := \Inj(U_1, V_1) \times \Inj(U_2, V_2)$ models simultaneous vertex embeddings $V(H) \hookrightarrow V'$ and rainbow edge-colourings $E(H) \hookrightarrow P'$ after deleting heavy vertices and colours. Finally, Subsection~(subsec:lambda-max-univ) pairs Theorem~(thm:master-cover) with Theorem~(thm:main-cover)(a) and exact bounded-degree $1$-density maxima (Theorem~(thm:lambda-max)) to establish Corollary~(cor:hypergraph-univ).

### Product swap-bijection injection local lemma

Let $U_1, V_1, U_2, V_2$ be finite sets with $|U_1| \le |V_1|$ and $|U_2| \le |V_2|$, and endow $\Omega := \Inj(U_1, V_1) \times \Inj(U_2, V_2)$ with the uniform probability measure. Given a finite index set $I$ and injections $g_{1, i} : U_{1, i} \hookrightarrow V_1$ ($U_{1, i} \subseteq U_1$) and $g_{2, i} : U_{2, i} \hookrightarrow V_2$ ($U_{2, i} \subseteq U_2$) for $i \in I$, put $A_i := \{(\phi_1, \phi_2) \in \Omega : \phi_1|_{U_{1, i}} = g_{1, i},\; \phi_2|_{U_{2, i}} = g_{2, i}\}$. Write $i \sim j$ ($i \neq j$) if $(U_{1, i} \cap U_{1, j}) \cup (g_{1, i}(U_{1, i}) \cap g_{1, j}(U_{1, j})) \cup (U_{2, i} \cap U_{2, j}) \cup (g_{2, i}(U_{2, i}) \cap g_{2, j}(U_{2, j})) \neq \emptyset$, and set $\Gamma(i) := \{j \in I \setminus \{i\} : i \sim j\}$.

**Lemma (Product swap-bijection negative dependency).** 
For every $i \in I$ and $S \subseteq I \setminus (\{i\} \cup \Gamma(i))$, letting $E_S := \bigcap_{j \in S} A_j^c$, we have $\Prb(A_i \mid E_S) \le \Prb(A_i)$ whenever $\Prb(E_S) > 0$. Consequently, by the asymmetric lopsided Lov\'asz local lemma of Erd\H{o}s and Spencer~\cite{ES91} (cf.\ Lu and Sz\'ekely~\cite{LSz07}), whenever $x_i \in [0, 1)$ ($i \in I$) satisfy $\Prb(A_i) \le x_i \prod_{j \in \Gamma(i)}(1 - x_j)$ for all $i \in I$, we have $\Prb\bigl(\bigcap_{i \in I} A_i^c\bigr) \ge \prod_{i \in I}(1 - x_i) > 0$.

**Proof.** 
Partition $\Omega$ into equal-sized fibres $F_{h_1, h_2} := \{(\phi_1, \phi_2) \in \Omega : \phi_1|_{U_{1, i}} = h_1,\; \phi_2|_{U_{2, i}} = h_2\}$ indexed by $(h_1, h_2) \in \Inj(U_{1, i}, V_1) \times \Inj(U_{2, i}, V_2)$ ($|F_{h_1, h_2}| = |A_i|$, $F_{g_{1, i}, g_{2, i}} = A_i$).

Fix $(h_1, h_2)$. For each $s \in \{1, 2\}$, set $R_{s, 0} := g_{s, i}(U_{s, i})$ and $R_{s, 1} := h_s(U_{s, i})$, pick a bijection $\tau_s : R_{s, 1} \setminus R_{s, 0} \xrightarrow{\sim} R_{s, 0} \setminus R_{s, 1}$, define $\sigma_s : V_s \setminus R_{s, 0} \to V_s \setminus R_{s, 1}$ by $\sigma_s := \tau_s$ on $R_{s, 1} \setminus R_{s, 0}$ and $\mathrm{id}$ on $V_s \setminus (R_{s, 0} \cup R_{s, 1})$, and set $\Phi_s(\phi_s)|_{U_{s, i}} := h_s$ and $\Phi_s(\phi_s)|_{U_s \setminus U_{s, i}} := \sigma_s \circ (\phi_s|_{U_s \setminus U_{s, i}})$. Then $\Phi(\phi_1, \phi_2) := (\Phi_1(\phi_1), \Phi_2(\phi_2))$ is a bijection $F_{g_{1, i}, g_{2, i}} \xrightarrow{\sim} F_{h_1, h_2}$.

If $(\phi_1, \phi_2) \in F_{g_{1, i}, g_{2, i}} \cap E_S$ and $\Phi(\phi_1, \phi_2) \in A_j$ for some $j \in S$, then for $s \in \{1, 2\}$ and $u \in U_{s, j}$ ($U_{s, j} \cap U_{s, i} = \emptyset$, $g_{s, j}(U_{s, j}) \cap R_{s, 0} = \emptyset$), the relation $\sigma_s(\phi_s(u)) = g_{s, j}(u) \notin R_{s, 0} \supseteq \sigma_s(R_{s, 1} \setminus R_{s, 0})$ forces $\phi_s(u) \in V_s \setminus (R_{s, 0} \cup R_{s, 1})$ and $\phi_s(u) = g_{s, j}(u)$, so $(\phi_1, \phi_2) \in A_j$, a contradiction. Summing $|A_i \cap E_S| \le |F_{h_1, h_2} \cap E_S|$ over $(h_1, h_2)$ gives $|A_i \cap E_S|\cdot|\Omega| \le |A_i|\cdot|E_S|$.

### Fibrewise hybrid Bernoulli domination, palette-folding, and birthday separation

To apply Theorem~(thm:main-cover) to randomly coloured $k$-graphs, we must pass from the mutually exclusive colour choices on each edge $e \in E_0$ to an independent product-Bernoulli measure on $E_0 \times [Q]$; because every rainbow copy uses at most one colour per edge, Bernoulli's inequality dominates the avoidance probability in one step. To cover all infinitely many palette sizes $Q \ge Q_0$ simultaneously without losing a $Q$-dependent factor, we fold $Q \in [Q_0, Q_*]$ down to $Q_0$ and separate all $Q \ge Q_*$ simultaneously via continuous uniform labels.

**Lemma (Single-valued fibrewise hybrid Bernoulli domination).** 
Let $E_0$ be a finite set, $Q \ge 1$ an integer, $p \in [0, 1]$, and $\cF \subseteq 2^{E_0 \times [Q]} \setminus \{\emptyset\}$ be single-valued on $E_0$ ($|F \cap (\{e\} \times [Q])| \le 1$ for all $F \in \cF$ and $e \in E_0$). For independent $G \sim \pi_p^{E_0}$ and $\chi_Q \sim \Unif([Q])^{E_0}$, set $R_{\mathrm{real}} := \{(e, \chi_Q(e)) : e \in G\}$ and let $R_{\mathrm{ind}} \sim \pi_{p/Q}^{E_0 \times [Q]}$. Then $\Prb(R_{\mathrm{real}} \in \cI(\cF)) \le \Prb(R_{\mathrm{ind}} \in \cI(\cF))$.

**Proof.** 
Enumerate $E_0 = \{e_1, \dots, e_m\}$. For $0 \le \ell \le m$, let $R^{(\ell)} := \bigsqcup_{j=1}^m (\{e_j\} \times R_j^{(\ell)})$ have independent fibres where $R_j^{(\ell)}$ ($j \le \ell$) is $\emptyset$ with probability $1 - p$ and $\{c\}$ with probability $p / Q$ ($c \in [Q]$), while $R_j^{(\ell)} \sim \pi_{p/Q}^{[Q]}$ ($j > \ell$), so $R^{(m)} \stackrel{d}{=} R_{\mathrm{real}}$ and $R^{(0)} \stackrel{d}{=} R_{\mathrm{ind}}$.

Fix $\ell \in \{1, \dots, m\}$, couple $R^{(\ell)}$ and $R^{(\ell - 1)}$ on $R_{-\ell} := \bigsqcup_{j \neq \ell} (\{e_j\} \times R_j^{(\ell)})$, and condition on $R_{-\ell} = W$. If $W \notin \cI(\cF)$, both conditional probabilities are $0$.

If $W \in \cI(\cF)$, let $C_*(W)$ be the set of colours $c \in [Q]$ for which some $F \in \cF$ satisfies $(e_\ell, c) \in F$ and $F \setminus \{(e_\ell, c)\} \subseteq W$. Single-valuedness on $\{e_\ell\}$ implies that for every $S \subseteq [Q]$, $W \cup (\{e_\ell\} \times S) \in \cI(\cF)$ holds if and only if $S \cap C_*(W) = \emptyset$. Putting $a := |C_*(W)|$ and $x := p / Q \in [0, 1]$, Bernoulli's inequality $1 - a x \le (1 - x)^a$ yields
\[
  \Prb\bigl(R^{(\ell)} \in \cI(\cF) \mid R_{-\ell} = W\bigr) \;=\; 1 - a x \;\le\; (1 - x)^a \;=\; \Prb\bigl(R^{(\ell - 1)} \in \cI(\cF) \mid R_{-\ell} = W\bigr).
\]
Averaging over $W$ and telescoping over $\ell = 1, \dots, m$ completes the proof.

**Lemma (Palette-folding reduction and global birthday separation).** \hfill

- \textup{(Palette-folding.)} Let $E_0$ be a finite set, $p \in (0, 1]$, and $Q \ge Q_0 \ge 1$ be integers. For independent $G \sim \pi_p^{E_0}$ and $\chi_Q \sim \Unif([Q])^{E_0}$, set $a := \lfloor Q / Q_0 \rfloor \ge 1$, $p' := \frac{a Q_0}{Q} p \in (p / 2, p]$, $G_{\mathrm{trim}} := \{e \in G : \chi_Q(e) \le a Q_0\}$, and $\widetilde{\chi}_{Q_0}(e) := \lceil \chi_Q(e) / a \rceil \in [Q_0]$ for $e \in G_{\mathrm{trim}}$. Then $(G_{\mathrm{trim}}, \widetilde{\chi}_{Q_0})$ has the exact law of $\pi_{p'}^{E_0}$ with an independent $\Unif([Q_0])$-colouring, and every $\widetilde{\chi}_{Q_0}$-rainbow subset of $G_{\mathrm{trim}}$ is a $\chi_Q$-rainbow subset of $G$.

- \textup{(Global birthday separation.)} For i.i.d.\ $U_e \sim \Unif((0, 1])$ ($e \in \binom{[n]}{k}$) with $\chi_Q(e) := \lceil Q U_e \rceil$ and any integer $Q_* \ge 1$, the event $\cE_{\mathrm{sep}}(Q_*)$ that $|U_e - U_{e'}| \ge 1 / Q_*$ for all distinct $e, e' \in \binom{[n]}{k}$ obeys $\Prb(\cE_{\mathrm{sep}}(Q_*)^c) < n^{2k} / Q_*$, and on $\cE_{\mathrm{sep}}(Q_*)$ the colouring $\chi_Q$ is injective on $\binom{[n]}{k}$ for every integer $Q \ge Q_*$ simultaneously.

**Proof.** 
For~(1), writing $Q = a Q_0 + b$ ($0 \le b < Q_0 \le a Q_0$) gives $\frac{a Q_0}{Q} > \frac{1}{2}$, $\Prb(e \notin G_{\mathrm{trim}}) = (1 - p) + p\frac{b}{Q} = 1 - p'$, and $\Prb(e \in G_{\mathrm{trim}},\, \widetilde{\chi}_{Q_0}(e) = c) = p\frac{a}{Q} = \frac{p'}{Q_0}$ independently across $e \in E_0$, while $\widetilde{\chi}_{Q_0}(e_1) \neq \widetilde{\chi}_{Q_0}(e_2)$ implies $\chi_Q(e_1) \neq \chi_Q(e_2)$. For~(2), i.i.d.\ $U, V \sim \Unif((0, 1])$ satisfy $\Prb(|U - V| < 1/Q_*) = 1 - (1 - 1/Q_*)^2 < 2/Q_*$; union-bounding over $\binom{\binom{n}{k}}{2} < \frac{1}{2} n^{2k}$ pairs gives $\Prb(\cE_{\mathrm{sep}}(Q_*)^c) < n^{2k} / Q_*$, and for $Q \ge Q_*$, $\chi_Q(e) = \chi_Q(e') = c$ forces $|U_e - U_{e'}| < 1/Q \le 1/Q_*$.

### Sharpened \texorpdfstring{$4^k$
{4\string^k}-base master rainbow almost-spanning \texorpdfstring{$k$}{k}-graph cover lemma}

Note why Theorem~(thm:master-cover) requires colour slack $Q \ge (1 + \delta_{\mathrm{col}}) e(H)$: when $Q = e(H)$, every rainbow copy of $H$ must use colour $1$ on some edge, so the singleton cover $\{\{(e, 1)\} : e \in \binom{V_{\mathrm{host}}}{k}\}$ has weight $\binom{\tilde{n}}{k}\,q / e(H)$, collapsing $\tau_{q/Q}$ by $\Theta(e(H)) = \Theta(\tilde{n})$ relative to the single-edge scale $m = \tilde{n}^k q$ (and in particular at $m = \tilde{n}$ for a $k$-matching with $e(H) = \Theta(\tilde{n})$ and $q \asymp \tilde{n}^{-(k - 1)}$, collapsing $\tau_{q/Q}$ from $\Omega(\tilde{n})$ to $O(1)$). With colour slack $\eta_{\mathrm{col}} > 0$, deleting heavy host vertices and heavy colours simultaneously leaves room to apply Lemma~(lem:prod-swap) (with the lopsided local lemma) using symmetric $(6/5)^{v + e}$ weights, cutting the exponential base to $4^k$.

**Lemma (Vertex-rooted and edge-rooted embedding counts).** 
Let $k \ge 2$ and $\Delta \ge 1$ be integers, let $H$ be a $k$-graph with $\Delta(H) \le \Delta$, and let $C$ be a $k$-graph without isolated vertices having $e(C) = t \ge 1$ edges and $u(C) = u \ge 1$ connected components (in its $2$-section). Let $\Emb(C, H)$ be the set of injective homomorphisms $\theta : V(C) \hookrightarrow V(H)$ ($\theta(e) \in E(H)$ for all $e \in E(C)$). Then:

- $|\Emb(C, H)| \le v(H)^u (\Delta(k - 1)!)^t$, and for any $w \in V(C)$ and $z \in V(H)$, $|\{\theta \in \Emb(C, H) : \theta(w) = z\}| \le v(H)^{u - 1}(\Delta(k - 1)!)^t$.

- For any $f_0 \in E(C)$ and $e_0 \in E(H)$, $|\{\theta \in \Emb(C, H) : \theta(f_0) = e_0\}| \le \frac{k}{\Delta}\,v(H)^{u - 1}(\Delta(k - 1)!)^t$; consequently, $|\Emb(C, H)| \le \frac{k}{\Delta}\,e(H)\,v(H)^{u - 1}(\Delta(k - 1)!)^t$.

**Proof.** 
Decomposing $C$ into its $u$ connected components reduces both parts to a single connected $k$-graph $D$ with $e(D) = t_0 \ge 1$ and no isolated vertices, fixing linear orders on $V(D)$ and $E(D)$.

For~(1), given $\theta(w_0) = z_0$, set $W_0 := \{w_0\}$, let $e_1 \in E(D)$ be the first edge containing $a_1 := w_0$, put $W_1 := e_1$, and while $W_j \subsetneq V(D)$, pick the first $e_{j+1} \in E(D)$ meeting both $W_j$ and $V(D) \setminus W_j$ (guaranteed by $2$-section connectedness), pick the first $a_{j+1} \in e_{j+1} \cap W_j$, and set $W_{j+1} := W_j \cup e_{j+1}$, stopping at $W_s = V(D)$ ($1 \le s \le t_0$). At each step $j = 1, \dots, s$, there are at most $\Delta$ edges $f_j = \theta(e_j) \in E(H)$ containing $\theta(a_j)$ and at most $(k - 1)!$ bijections $e_j \setminus W_{j-1} \to f_j \setminus \theta(e_j \cap W_{j-1})$, giving at most $(\Delta(k - 1)!)^s \le (\Delta(k - 1)!)^{t_0}$ vertex-rooted embeddings.

For~(2), given $\theta(f_0) = e_0$, there are $k!$ bijections $\theta|_{f_0} : f_0 \xrightarrow{\sim} e_0$; initializing $W_1 := f_0$ ($e_1 := f_0$) and running the remaining $s - 1 \le t_0 - 1$ steps yields at most $k!(\Delta(k - 1)!)^{t_0 - 1} = \frac{k}{\Delta}(\Delta(k - 1)!)^{t_0}$ edge-rooted embeddings. Summing over $e_0 \in E(H)$ on the component containing $f_0$ and multiplying by part~(1) on the other $u - 1$ components proves~(2).

**Theorem (Master rainbow almost-spanning $k$-graph cover lemma).** 
Let $k \ge 2$ and $\Delta \ge 1$ be integers, $\eta \in (0, 1)$, $\delta_{\mathrm{col}} > 0$, $\eta_{\mathrm{col}} := \frac{\delta_{\mathrm{col}}}{1 + \delta_{\mathrm{col}}}$, and $K_1^{\rbw}(k, \Delta) := 144\,\Delta\,(k - 1)!\,4^k$. Let $|V_{\mathrm{host}}| = \tilde{n} \ge 1$, let $H$ be a $k$-graph with $v(H) \le (1 - \eta)\tilde{n}$, $\Delta(H) \le \Delta$, and $e(H) \ge 1$, and let $Q \in \mathbb{Z}$ satisfy $Q \ge (1 + \delta_{\mathrm{col}}) e(H)$ (so $e(H) \le (1 - \eta_{\mathrm{col}}) Q$). Define on $\binom{V_{\mathrm{host}}}{k} \times [Q]$ the rainbow copy hypergraph
\[
  \cF_{H, Q}^{\rbw}(V_{\mathrm{host}}) \;:=\; \Bigl\{\bigl\{(\phi(e), \sigma(e)) : e \in E(H)\bigr\} : \phi \in \Inj(V(H), V_{\mathrm{host}}),\; \sigma \in \Inj(E(H), [Q])\Bigr\}.
\]
For every $q > 0$ and $m \ge \tilde{n}$ satisfying $\tilde{n}^{v(F)} q^{e(F)} \ge K_1^{\rbw}(k, \Delta)^{e(F)} m$ for all $F \subseteq H$ with $e(F) \ge 1$, setting $q_{\mathrm{col}} := q / Q$ gives
\begin{equation}
  \tau_{q_{\mathrm{col}}}\bigl(\cF_{H, Q}^{\rbw}(V_{\mathrm{host}})\bigr) \;\ge\; \frac{\min(\eta, \eta_{\mathrm{col}})}{k}\,m.
\end{equation}

**Proof.** 
Here $\tilde{n} > v(H) \ge k \ge 2$ gives $\tilde{n} \ge 3$ and $Q > e(H) \ge 1$ gives $Q \ge 2$, so $\cF_{H, Q}^{\rbw}(V_{\mathrm{host}}) \neq \emptyset$. Restricting any cover $\cC$ to
\[
  \cC^* \;:=\; \left\{C \in \cC : C \text{ is single-valued on } \binom{V_{\mathrm{host}}}{k},\; \text{injective on } [Q],\; 1 \le |C| \le e(H)\right\}
\]
preserves coverage without increasing $w_{q_{\mathrm{col}}}$.

If $\tilde{n} < 8$, induction on $k \ge 2$ shows $K_1^{\rbw}(k, \Delta) \ge 144(k - 1)! 4^k > e \cdot 7^k$ (at $k = 2$, $2{,}304 > e \cdot 49$, and stepping $k \to k + 1$ multiplies by $4k \ge 8 > 7$), so a single edge $F_0 \subseteq H$ gives $q \ge K_1^{\rbw} m / \tilde{n}^k > e m$. Fixing $\phi_0 \in \Inj(V(H), V_{\mathrm{host}})$ and sampling $\sigma \sim \Unif(\Inj(E(H), [Q]))$, the elementary falling-factorial bound $(M)_t \ge (M/e)^t$ for integers $M \ge 1$ and $0 \le t \le M$ (since $t \mapsto e^t (M)_t / M^t$ is log-concave with values $1$ at $t = 0$ and $e^M M! / M^M > 1$ at $t = M$) yields $1 \le \sum_{C \in \cC^*} \frac{1}{(Q)_{|C|}} \le \sum_{C \in \cC^*} (e/Q)^{|C|}$, whence $w_{q_{\mathrm{col}}}(\cC^*) = \sum_{C \in \cC^*} (q/e)^{|C|}(e/Q)^{|C|} \ge q/e > m > \frac{\min(\eta, \eta_{\mathrm{col}})}{k} m$.

Assume now that $\tilde{n} \ge 8$, and suppose for contradiction that $w_{q_{\mathrm{col}}}(\cC^*) < \frac{\min(\eta, \eta_{\mathrm{col}})}{k} m$. For each $C \in \cC^*$, let $C_{\mathrm{gr}} := \{f : (f, c) \in C\}$ ($e(C_{\mathrm{gr}}) = |C|$, $v(C_{\mathrm{gr}}) \le k|C|$), $\Col(C) := \{c : (f, c) \in C\}$ ($|\Col(C)| = |C|$), and $\chi_C : E(C_{\mathrm{gr}}) \xrightarrow{\sim} \Col(C)$. Put $\cC_v := \{C \in \cC^* : v \in V(C_{\mathrm{gr}})\}$, $\cC_c := \{C \in \cC^* : c \in \Col(C)\}$, and delete the heavy vertex and colour sets
\[
  X_{\mathrm{vert}} := \left\{v \in V_{\mathrm{host}} : w_{q_{\mathrm{col}} / 2}(\cC_v) \ge \frac{3 m}{\tilde{n}}\right\},
  \qquad
  X_{\mathrm{col}} := \left\{c \in [Q] : w_{q_{\mathrm{col}} / 2}(\cC_c) \ge \frac{3 m}{k Q}\right\}.
\]
Using $t 2^{-t} \le \frac{1}{2}$ ($t \ge 1$), double counting gives $|X_{\mathrm{vert}}|\frac{3m}{\tilde{n}} \le \frac{k}{2} w_{q_{\mathrm{col}}}(\cC^*) < \frac{\eta}{2} m$ and $|X_{\mathrm{col}}|\frac{3m}{k Q} \le \frac{1}{2} w_{q_{\mathrm{col}}}(\cC^*) < \frac{\eta_{\mathrm{col}}}{2 k} m$. Hence $V' := V_{\mathrm{host}} \setminus X_{\mathrm{vert}}$ has $n' := |V'| > (1 - \frac{\eta}{6})\tilde{n} > \max(v(H), \frac{5}{6}\tilde{n})$ and $P' := [Q] \setminus X_{\mathrm{col}}$ has $Q' := |P'| > (1 - \frac{\eta_{\mathrm{col}}}{6}) Q > \max(e(H), \frac{5}{6} Q)$ ($Q' \ge e(H) + 1 \ge 2$).

Sample $(\phi, \sigma) \sim \Unif(\Inj(V(H), V') \times \Inj(E(H), P'))$. Let $\cT$ be all triples $\tau = (B, C, \psi)$ with $C \in \cC^*$, $V(C_{\mathrm{gr}}) \subseteq V'$, $\Col(C) \subseteq P'$, $B \subseteq H$ without isolated vertices, and $\psi : V(B) \xrightarrow{\sim} V(C_{\mathrm{gr}})$ an isomorphism $B \cong C_{\mathrm{gr}}$ (inducing $\rho_\tau := \chi_C \circ \psi$).

Define $A_\tau := \{\phi|_{V(B)} = \psi,\; \sigma|_{E(B)} = \rho_\tau\}$ and $x_\tau := (\frac{6}{5})^{v(B) + e(B)} \Prb(A_\tau) = \frac{(6/5)^{v(B)}}{(n')_{v(B)}}\frac{(6/5)^{e(B)}}{(Q')_{e(B)}}$. Since $(n')_v \ge (n'/e)^v$, $\frac{2^t}{(Q')_t} \le 1$ for $1 \le t \le Q' - 1$ (every factor satisfies $Q' - j \ge 2$), $36e < 100$ (so $\frac{36e}{25} < 4$), $\tilde{n} \ge 8$, $v(B) \ge k \ge 2$, and $1 \le e(B) \le Q' - 1$, we have $x_\tau \le \frac{(6/5)^{v(B)}}{(n')_{v(B)}} < (4/\tilde{n})^{v(B)} \le \frac{1}{4}$; moreover, at $t = 1$, $\frac{6/5}{(Q')_1} < \frac{36}{25 Q}$, while for $t \ge 2$, $\frac{(6/5)^t}{(Q')_t} < (4/Q)^t$.

Next, for any $z \in V' \sqcup V(H) \sqcup P' \sqcup E(H)$ and integers $v, t, u \ge 1$, we bound the count $N_z(v, t, u)$ of triples $\tau = (B, C, \psi) \in \cT$ touching $z$ with $(v(B), e(B), u(B)) = (v, t, u)$ uniformly by
\begin{equation}
  N_z(v, t, u) \;\le\; 3\left(\frac{2 Q \Delta(k - 1)!}{q}\right)^t \tilde{n}^{u - 1} m,
\end{equation}
identifying each $\tau$ with $C \in \cC^*$ and $\theta := \psi^{-1} \in \Emb(C_{\mathrm{gr}}, H)$. For host elements: if $z \in V'$ ($z \notin X_{\mathrm{vert}}$), there are fewer than $\frac{3 m}{\tilde{n}}(2Q/q)^t$ choices of $C \in \cC_z$ of size $t$, each admitting at most $v(H)^u(\Delta(k - 1)!)^t \le \tilde{n}^u(\Delta(k - 1)!)^t$ embeddings by Lemma~(lem:emb-count)(1); if $z \in P'$ ($z \notin X_{\mathrm{col}}$), there are fewer than $\frac{3 m}{k Q}(2Q/q)^t$ choices of $C \in \cC_z$, each admitting at most $\frac{k}{\Delta} e(H) v(H)^{u - 1}(\Delta(k - 1)!)^t < k Q\tilde{n}^{u - 1}(\Delta(k - 1)!)^t$ embeddings by Lemma~(lem:emb-count)(2) and $e(H) < Q$.

For guest elements, $w_{q_{\mathrm{col}}}(\cC^*) < \frac{m}{k}$ yields fewer than $\frac{m}{k}(Q/q)^t$ choices of $C \in \cC^*$ of size $t$. If $z \in V(H)$, there are $v \le k t \le k\cdot 2^t$ choices for the preimage $w \in V(C_{\mathrm{gr}})$ with $\theta(w) = z$ and at most $\tilde{n}^{u - 1}(\Delta(k - 1)!)^t$ vertex-rooted embeddings by Lemma~(lem:emb-count)(1); if $z \in E(H)$, there are $t \le 2^t$ choices for the preimage edge $f_0 \in E(C_{\mathrm{gr}})$ with $\theta(f_0) = z$ and at most $\frac{k}{\Delta} v(H)^{u - 1}(\Delta(k - 1)!)^t \le k\tilde{n}^{u - 1}(\Delta(k - 1)!)^t$ edge-rooted embeddings by Lemma~(lem:emb-count)(2). All four cases establish~(eq:master-Nz).

Across the $u$ components of $B$, the density hypothesis gives $q^{-t} \le (K_1^{\rbw})^{-t} \tilde{n}^v m^{-u}$ (with $(\tilde{n}/m)^{u - 1} \le 1$). Inserting~(eq:master-Nz) at $t = 1$ ($v = k, u = 1$) gives $\sum_{\tau \ni z, e(B) = 1} x_\tau < \frac{3 \cdot 2 \cdot 36}{25 \cdot 144} = \frac{3}{50}$. For $t \ge 2$, each $t_j$-edge component has at most $(k - 1)t_j + 1$ vertices, so $v(B) \le (k - 1)t + u$, $\sum_{u=1}^t \sum_{v=k}^{(k - 1)t + u} 4^v < \frac{16}{9} 4^{k t}$, and $\frac{8\Delta(k - 1)! 4^k}{K_1^{\rbw}} = \frac{1}{18}$ gives
\[
  \sum_{\substack{\tau \ni z \\ e(B) \ge 2}} x_\tau \;<\; 3\cdot\frac{16}{9}\sum_{t = 2}^{\infty} 18^{-t} \;=\; \frac{8}{459}.
\]
Thus $\sum_{\tau \ni z} x_\tau < \frac{3}{50} + \frac{8}{459} = \frac{1777}{22950}$. Because $e^7 > 1096 > (4/3)^{24}$ implies $1 - x \ge e^{-\frac{7}{6} x}$ on $[0, 1/4]$ and $\frac{7}{6}\cdot 2 \cdot \frac{1777}{22950} = \frac{12439}{68850} < \frac{2}{11} < \ln(\frac{6}{5})$, every $\tau_0 \in \cT$ (touching $2(v(B_0) + e(B_0))$ elements $z$) obeys $x_{\tau_0}\prod_{\tau' \in \Gamma(\tau_0)}(1 - x_{\tau'}) > \Prb(A_{\tau_0})$. Lemma~(lem:prod-swap) yields a rainbow embedding avoiding $\cC^*$, a contradiction, proving~(eq:master-cover-bound).

### Exact maximum \texorpdfstring{$1$
{1}-densities and proof of Corollary~(cor:hypergraph-univ)}

**Theorem (Exact attainment of $\lambda_{\max}(k, \Delta)$ and $\lambda_{k\text{-}\mathrm{part}}(k, \Delta)$).** 
Let $k \ge 2$ and $\Delta \ge 1$ be integers, let $v_0 \ge k$ be maximal with $\binom{v_0 - 1}{k - 1} \le \Delta$, set $v_1 := k\lceil (v_0 + 1)/k \rceil$, and set $s_0 := \lfloor \Delta^{1/(k - 1)} \rfloor \ge 1$. Then $\max_{H : \Delta(H) \le \Delta} m_1(H) = \lambda_{\max}(k, \Delta)$ and $\max\{m_1(H) : H \text{ is } k\text{-partite},\; \Delta(H) \le \Delta\} = \lambda_{k\text{-}\mathrm{part}}(k, \Delta)$ satisfy~(eq:lambda-max-cor), and each maximum is attained by an explicit finite $k$-graph of maximum degree at most $\Delta$.

**Proof.** 
For general $k$-graphs: because $k \mid v_1$, every $v > v_1$ obeys $\frac{\lfloor \Delta v / k \rfloor}{v - 1} \le \frac{\Delta v}{k(v - 1)} < \frac{\lfloor \Delta v_1 / k \rfloor}{v_1 - 1}$, while on $k \le v \le v_0$, $g(v) := \frac{\binom{v}{k}}{v - 1}$ has $\frac{g(v + 1)}{g(v)} = \frac{v^2 - 1}{v^2 - (k - 1)v} > 1$. Attainment holds via $K_{v_0}^{(k)}$ at $v_0$, or at $v^* \in \{v_0 + 1, \dots, v_1\}$ by choosing an $e^*$-edge $k$-graph $F^*$ on $[v^*]$ ($e^* := \lfloor \Delta v^* / k \rfloor < \binom{v^*}{k}$) minimizing $\sum_{u=1}^{v^*} \deg_{F^*}(u)^2$: if $\deg(x) \ge \Delta + 1$ and $\deg(y) \le \Delta - 1$, some $(k - 1)$-set $S \subseteq [v^*] \setminus \{x, y\}$ has $S \cup \{x\} \in E(F^*)$ and $S \cup \{y\} \notin E(F^*)$, and swapping $S \cup \{x\} \mapsto S \cup \{y\}$ strictly decreases $\sum \deg^2$.

For $k$-partite $F$ with part sizes $a_1 \le \dots \le a_k$ ($v = \sum a_j \ge 2$): if $a_1 = 0$, $e(F) = 0$; if $a_k > a_1 \ge 1$, then $v - 1 \ge k a_1$ and $e(F) \le \Delta a_1$ give $\frac{e(F)}{v - 1} \le \frac{\Delta}{k} < \frac{\Delta(s_0 + 1)}{k(s_0 + 1) - 1}$; if $a_1 = \dots = a_k = s \ge 1$, then $e(F) \le \min(s^k, \Delta s)$, with $\frac{s^k}{k s - 1}$ increasing on $1 \le s \le s_0$ and $\frac{\Delta s}{k s - 1}$ decreasing on $s \ge s_0 + 1$. Attainment holds via $K_{s_0, \dots, s_0}^{(k)}$ and the union of any $\Delta$ edge-disjoint cyclic $1$-factors $\{\{(1, x), (2, x + c_2), \dots, (k, x + c_k)\} : x \in \mathbb{Z}_{s_0 + 1}\}$ ($\mathbf{c} \in \mathbb{Z}_{s_0 + 1}^{k - 1}$, since $(s_0 + 1)^{k - 1} > \Delta$).

**Proof (Proof of Corollary~(cor:hypergraph-univ)).** 
If $\lambda < \frac{1}{k - 1}$ or $e(H) = 0$, rainbow containment holds deterministically. Assume $\lambda \ge \frac{1}{k - 1}$, $n \ge n_0^{\rbw}(k, \Delta, \eta, \delta_{\mathrm{col}}, \alpha)$, and $p \in (0, 1]$ with $p \ge C_{k, \Delta, \alpha}^{\rbw}(\ln n)^2 n^{-1/\lambda}$. Fix $U \subseteq [n]$ ($\tilde{n} := |U| \ge \alpha n$), a $k$-graph $H$ on $[v]$ ($k \le v \le (1 - \eta)\tilde{n} < n$, $\Delta(H) \le \Delta$, $m_1(H) \le \lambda$, $e(H) \ge 1$), and $Q \ge Q_0 := \lceil(1 + \delta') e(H)\rceil$ ($2 \le Q_0 \le 2 e(H) \le n^k$).

Applying Lemma~(lem:palette-fold)(1) on $E_0 := \binom{U}{k}$ ($p' \in (p/2, p]$, $p_{\mathrm{col}}' := p'/Q_0 \in (0, 1/2] \subset (0, 1)$) and Lemma~(lem:hybrid-dom) to $\cF_{H, Q_0}^{\rbw}(U)$ reduces the failure event to the independent product measure on $\binom{U}{k} \times [Q_0]$. Here $N_{\mathrm{cc}} \le N_0 \le \binom{\tilde{n}}{k} Q_0 < n^{2k}$ gives $\ln N_{\mathrm{cc}} < 2k\ln n$, and $e r_0 < n^{k + 1}$ gives $\ln(e r_0) < (k + 1)\ln n$.

Setting $q := \frac{p}{4 C_0 k(k + 1)(\ln n)^2}$ and $q_{\mathrm{col}} := q / Q_0$ gives $p_{\mathrm{col}}' / q_{\mathrm{col}} = p' / q > 2 C_0 k(k + 1)(\ln n)^2 > C_0(\ln N_{\mathrm{cc}})\ln(e r_0)$ and $q \ge K_1^{\rbw}(k, \Delta)\tilde{n}^{-1/\lambda}$. Theorem~(thm:master-cover) ($m = \tilde{n}$) gives $\tau_{q_{\mathrm{col}}}(\cF_{H, Q_0}^{\rbw}(U)) \ge \frac{\eta_{\mathrm{eff}}}{k}\tilde{n} \ge \frac{\eta_{\mathrm{eff}}\alpha}{k} n$, so Theorem~(thm:main-cover)(a) yields
\begin{equation}
  -\ln \Prb\bigl(H \not\subseteq_{\rbw, Q} G[U]\bigr) \;\ge\; M_{p'/Q_0}\bigl(\cF_{H, Q_0}^{\rbw}(U)\bigr) \;>\; c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}\,\alpha\,n\,(\ln n)^2 \;=:\; E_n.
\end{equation}

Set $Q_* := \lceil n^{2k} \exp(E_n / 3) \rceil$ ($Q_* - Q_0 + 1 < n^{2k}\exp(E_n / 3)$). For $n \ge \max(3, \Delta, 2k)$, $2^n < n^{2n - 3}$ bounds the number of pairs $(U, H)$ by $2^n \cdot n \cdot (\Delta n)\cdot n^{\Delta n} < \exp((\Delta + 2) n \ln n)$, and $2k\ln n \le n\ln n$.

Because $n \ge n_0^{\rbw}$ implies $(\Delta + 3) n \ln n \le \frac{1}{3} E_n$ and $E_n / 12 > \ln 2$, union-bounding~(eq:rbw-univ-M) over all $(U, H)$ ($e(H) \ge 1$) and $Q \in [Q_0(H), Q_*]$ (total at most $\exp(-E_n / 3)$) together with $\Prb(\cE_{\mathrm{sep}}(Q_*)^c) < n^{2k}/Q_* \le \exp(-E_n / 3)$ from Lemma~(lem:palette-fold)(2) (covering all $Q > Q_*$ simultaneously) yields failure probability at most $2\exp(-E_n / 3) < \exp(-E_n / 4)$. Parts~(i) and~(ii) follow from $v(F) \ge (k - 1)e(F) + 1$ on loose $k$-hyperforests, Theorem~(thm:lambda-max), and Markov's inequality on $\lfloor (1 - \eta)n / v(F^*) \rfloor$ vertex-disjoint copies of each extremizer.

## Lower Tails, Convex Interpolation, and Proof of Corollary~(cor:lower-tails
)

To pass from individual Janson lower tails to simultaneous universal lower tails across all $H \in \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k)$, we lower-bound $\Phi_H(n, \tilde{q})$ uniformly in terms of $(\lambda_1, \lambda_k)$. Combining the $1$-density constraint $v \ge 1 + e/\lambda_1$ with the $k$-density constraint $v \ge k + (e - 1)/\lambda_k$ shows that single edges minimize $n^v \tilde{q}^e$ once $\tilde{q} \ge n^{-1/\lambda_k}$ (yielding exact $\frac{p}{\tilde{q}} \cdot n^k\tilde{q} = n^k p$ Poisson cancellation of $(\ln n)^2$), while in the intermediate window $n^{-1/\lambda_1} \le \tilde{q} < n^{-1/\lambda_k}$ taking the unique convex combination that cancels $e$ produces the interpolation exponent $\beta = \frac{(k - 1)\lambda_k - 1}{\lambda_k - \lambda_1}$.

**Lemma (Exact $m_1$-to-$m_{(k)}$ convex interpolation).** 
Let $k \ge 2$, $n \ge 2$, $\lambda_1 \ge \frac{1}{k - 1}$, $\lambda_k \ge 0$, and let $H$ be a $k$-graph with $e(H) \ge 1$, $m_1(H) \le \lambda_1$, and $m_{(k)}(H) \le \lambda_k$. For every $\tilde{q} \ge n^{-1/\lambda_1}$, define
\begin{equation}
  \Psi_{k; \lambda_1, \lambda_k}(n, \tilde{q}) \;:=\; \begin{cases}
    n^k\,\tilde{q} & \text{if } \lambda_k \le \lambda_1 \text{ or } \tilde{q} \ge n^{-1/\lambda_k}, \\[3pt]
    n\,(n\,\tilde{q}^{\lambda_1})^\beta & \text{if } \lambda_k > \lambda_1 \text{ and } n^{-1/\lambda_1} \le \tilde{q} < n^{-1/\lambda_k},
  \end{cases}
\end{equation}
where $\beta := \frac{(k - 1)\lambda_k - 1}{\lambda_k - \lambda_1} > 0$ when $\lambda_k > \lambda_1$. Then $\Phi_H(n, \tilde{q}) \ge \Psi_{k; \lambda_1, \lambda_k}(n, \tilde{q}) \ge n$.

**Proof.** 
Fix $F \subseteq H$ with $e := e(F) \ge 1$ and $v := v(F) \ge k$, and put $\alpha := -\log_n \tilde{q} \le 1/\lambda_1$. Always $v \ge 1 + e/\lambda_1$; if $e \ge 2$, then $v \ge k + 1$ forces $0 < \frac{e - 1}{v - k} \le m_{(k)}(H) \le \lambda_k$ (so $e \ge 2$ is vacuous when $\lambda_k = 0$) and $v \ge k + (e - 1)/\lambda_k$.

If $\lambda_k \le \lambda_1$ or ($\lambda_k > \lambda_1$ and $\tilde{q} \ge n^{-1/\lambda_k}$), then $e = 1$ gives $n^v \tilde{q}^e \ge n^k \tilde{q} \ge n$, while $e \ge 2$ ($\lambda_k > 0$, $n^{1/\lambda_k}\tilde{q} \ge 1$) gives $n^v \tilde{q}^e = n^k \tilde{q}\cdot n^{v - k}\tilde{q}^{e - 1} \ge n^k \tilde{q}(n^{1/\lambda_k}\tilde{q})^{e - 1} \ge n^k \tilde{q} \ge n$.

If $\lambda_k > \lambda_1$ and $n^{-1/\lambda_1} \le \tilde{q} < n^{-1/\lambda_k}$, set $\theta := \frac{\alpha - 1/\lambda_k}{1/\lambda_1 - 1/\lambda_k} \in (0, 1]$, so $\frac{\theta}{\lambda_1} + \frac{1 - \theta}{\lambda_k} = \alpha$. For $e \ge 2$,
\[
  v - \alpha e \;\ge\; \theta\!\left(1 + \frac{e}{\lambda_1}\right) + (1 - \theta)\!\left(k + \frac{e - 1}{\lambda_k}\right) - \alpha e \;=\; 1 + \beta(1 - \alpha\lambda_1),
\]
and for $e = 1$, $v - \alpha \ge 1 + \beta(1 - \alpha\lambda_1)$ likewise holds. Exponentiating in base $n$ gives $n^v \tilde{q}^e \ge n(n\tilde{q}^{\lambda_1})^\beta \ge n$.

**Proof (Proof of Corollary~(cor:lower-tails)).** 
For~(a), since $e(H) \ge 1$ and $v(H) \le (1 - \eta)n$, we have $n \ge k + 1 \ge 3$. Put $Q_0 := \lceil(1 + \delta') e(H)\rceil \in [2, n^k]$, apply Lemmas~(lem:palette-fold)(1) and~(lem:hybrid-dom) ($p' \in (p/2, p]$, $p_{\mathrm{col}}' := p'/Q_0 \in (0, 1/2]$), and set $q := K_1^{\rbw}(k, \Delta)\tilde{q}_H = p / L_H(n)$ and $q_{\mathrm{col}} := q / Q_0$. On $\cF_{H, Q_0}^{\rbw}([n])$ ($r_0 = e(H)$, $C_0(\ln N_{\mathrm{cc}})\ln(e r_0) < 2 C_0 k(k + 1)(\ln n)^2$), we have
\[
  \frac{p_{\mathrm{col}}'}{q_{\mathrm{col}}} \;=\; \frac{p'}{q} \;>\; \frac{1}{2}\,L_H(n) \;=\; \min\bigl(5\,r_0,\; 2\,C_0\,k(k + 1)\,(\ln n)^2\bigr) \;\ge\; K_*\bigl(\cF_{H, Q_0}^{\rbw}([n])\bigr)
\]
and $\Phi_H(n, q / K_1^{\rbw}) = \Phi_H(n, \tilde{q}_H) \ge n$. Applying Theorem~(thm:master-cover) ($m = \Phi_H(n, \tilde{q}_H)$) and Theorem~(thm:main-cover)(a) yields
\begin{align*}
  -\ln\Prb\bigl(H \not\subseteq_{\rbw, Q} G\bigr)
  &\;\ge\; \frac{p}{3 q}\,\frac{\eta_{\mathrm{eff}}}{k}\,\Phi_H(n, \tilde{q}_H) \\
  &\;=\; c_{k, \Delta, \eta, \delta_{\mathrm{col}}}^{\mathrm{Pois}}\,\frac{p}{\tilde{q}_H}\,\Phi_H(n, \tilde{q}_H) \;\ge\; c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}}\,(\ln n)^2\,\Phi_H(n, \tilde{q}),
\end{align*}
establishing~(eq:janson-indiv) (since $\tilde{q}_H \ge \tilde{q}$ and $q' \mapsto p\,n^{v(F)}(q')^{e(F) - 1}$ is nondecreasing for $e(F) \ge 1$). For the converse lower bound at $p \in (0, 1/2]$, pick any $F_* \subseteq H$ with $e(F_*) \ge 1$, delete its isolated vertices so $K_n^{(k)}$ contains at most $n^{v(F_*)}$ copies of $F_*$, intersect their downward-closed avoidance events via Harris's inequality, and apply $1 - x \ge e^{-2x}$ ($x = p^{e(F_*)} \in (0, 1/2]$) to obtain $\Prb(H \not\subseteq_{\rbw, Q} G) \ge \Prb(H \not\subseteq G) \ge \exp(-2\Phi_H(n, p)) \ge \exp(-2 n^{v(F_*)} p^{e(F_*)})$.

For~(b), restrict to $\cU^+ := \{H \in \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k) : e(H) \ge 1\}$, which satisfies $|\cU^+| \le \exp((\Delta + 1) n \ln n)$. By Lemma~(lem:convex-interp) (with~(eq:psi-interp)) and part~(a), we obtain $\Prb(H \not\subseteq_{\rbw, Q} G) \le \exp(-E(n, p))$ for $E(n, p) := c_{k, \Delta, \eta, \delta_{\mathrm{col}}}^{\mathrm{Pois}} \frac{p}{\tilde{q}} \Psi_{k; \lambda_1, \lambda_k}(n, \tilde{q}) \ge c_{k, \eta, \delta_{\mathrm{col}}}^{\mathrm{J}} n (\ln n)^2$.

Set $Q_* := \lceil n^{2k}\exp(E(n, p)/3)\rceil$. The bound $n \ge n_0^{\mathrm{tail}}$ guarantees $(\Delta + 2) n \ln n \le \frac{1}{3} E(n, p)$ and $E(n, p)/12 > \ln 2$. Union-bounding over $\cU^+ \times [Q_0(H), Q_*]$ together with $\Prb(\cE_{\mathrm{sep}}(Q_*)^c) < n^{2k}/Q_* \le \exp(-E(n, p)/3)$ yields failure probability strictly below $2\exp(-E(n, p)/3) < \exp(-E(n, p)/4)$, establishing~(eq:univ-tail-interp) and~(eq:univ-tail-pois) (with $\frac{p}{\tilde{q}}\cdot n^k\tilde{q} = n^k p$ cancelling $(\ln n)^2$ identically in the Poisson regime).

**Remark ($d$-degenerate $k$-graphs, planar graphs, and high-girth graphs).** 
Peeling a degeneracy ordering of any $v$-vertex ($v \ge k$) sub-hypergraph $F$ of a $d$-degenerate $k$-graph $H$ ($k \ge 2$, $d \ge 1$) removes at most $d$ edges per vertex for $v - k$ steps and leaves at most $1$ edge on the last $k$ vertices, so $e(F) \le d(v - k) + 1$, giving $m_1(H) \le d$ and $m_{(k)}(H) \le d$. Hence Corollary~(cor:hypergraph-univ) gives vertex-resilient optimal-palette rainbow universality for all bounded-degree $d$-degenerate $k$-graphs at $p \ge C_{k, \Delta, \alpha}^{\rbw}(\ln n)^2 n^{-1/d}$, and Corollary~(cor:lower-tails)(b)(ii) ($\lambda_k = \lambda_1 = d$) yields the log-free Poisson universal lower tail $\exp(-\frac{c^{\mathrm{Pois}}}{4} n^k p)$ right at $n^{-1/d}$. Likewise, planar graphs ($e(F) \le 3v(F) - 6$ for $v(F) \ge 3$) satisfy $m_1(H) \le \frac{3}{2}, 2, \frac{12}{5}, \frac{30}{11}$ for $\Delta = 2, 3, 4, 5$ (attained by $K_3, K_4$, the octahedron, and the icosahedron; sharpening~\cite[Corollary~5.5]{CMMR26} for $\Delta \in \{4, 5\}$ via Theorem~(thm:spanning)(a), cf.~\cite[Corollary~1.4]{HZ26}) and $m_1(H), m_2(H) < 3$ for $\Delta \ge 6$ (Poisson lower tail $\exp(-\Omega(n^2 p))$ at $p \ge C_{2, \Delta}^{\rbw}(\ln n)^2 n^{-1/3}$), while girth at least $g \ge 3$ gives $m_1(H) \le \max\bigl(1, \frac{\Delta g}{2(g - 1)}\bigr)$.

## Spread Large Deviations, Question~7.1, Benchmarks, and Component-Localized Containers

### Weak LP duality and proof of Corollary~(cor:spread-cs71
)

**Proof (Proof of Corollary~(cor:spread-cs71)).** 
For part~(i), taking $y_S := \ind_{S \in \cC}$ for any integral cover $\cC$ gives $\tau_{q_0}^*(\cF) \le \tau_{q_0}(\cF)$, so Theorem~(thm:main-cover)(a)--(b) immediately yields~(eq:spread-ld). Moreover, if $\cF \neq \emptyset$ supports a $(q_0, W)$-spread probability measure $\mu$ ($W > 0$), then for every fractional cover $y$ interchanging finite sums gives
\[
  1 \;=\; \sum_{E \in \cF} \mu(E) \;\le\; \sum_{E \in \cF} \mu(E)\sum_{\emptyset \neq S \subseteq E} y_S \;=\; \sum_{\emptyset \neq S \subseteq V_0} y_S \sum_{\substack{E \in \cF \\ S \subseteq E}} \mu(E) \;\le\; W^{-1}\sum_{\emptyset \neq S \subseteq V_0} y_S\,q_0^{|S|},
\]
so taking the infimum over $y$ gives $\tau_{q_0}^*(\cF) \ge W$.

For part~(ii), note that $\cF[V_p] = \emptyset$ holds if and only if $V_p \in \cI(\cF)$, and for any $q > 0$, $\tau_q(\cF) = \tau_q(\cF_0)$ is attained by a cover in $2^{\Vact(\cF_0)} \setminus \{\emptyset\}$ of $\cF_0$ (hence of $\cF$). The cases $p = 0$ ($\cG = \cF_0$, $w_0(\cG) = 0$), $p = 1$ ($\cG = \emptyset$ if $\cF_0 = \emptyset$, $\cG = \cF_0$ if $\cF_0 \neq \emptyset$), and $\cF_0 = \emptyset$ ($\cG = \emptyset$) are immediate. Assume $p \in (0, 1)$ and $\cF_0 \neq \emptyset$. At $q_* := p / K_{\mathrm{poly}}(\cF_0)$ (note $K_{\mathrm{poly}}(\cF_0) \ge 1{,}800$), Theorem~(thm:main-cover)(a) gives $M_p(\cF) \ge \frac{2}{3} K_{\mathrm{poly}}(\cF_0)\,\tau_{q_*}(\cF_0)$, so picking a $q_*$-optimal cover $\cG_* \subseteq 2^{\Vact(\cF_0)} \setminus \{\emptyset\}$ of $\cF_0$ yields the boosted bound.

For~(eq:cs71-bound), for each component $\cF_{0, \alpha}$ ($\alpha \in \cA$), Theorem~(thm:main-cover)(a) (using $K_{\mathrm{poly}}(\cF_{0, \alpha}) \ge 1{,}800$) and Lemma~(lem:small-edge)(2)(ii) at $\rho = p$ (trivial if $|V_\alpha| = 1$) give $M_p(\cF_{0, \alpha}) \ge \tau_{p / K_{\mathrm{CS}}(\cF_{0, \alpha})}(\cF_{0, \alpha})$. If moreover $M_{\min(p, 2/3)}(\cF_{0, \alpha}) \le \ln(450\ln(e r_{0, \alpha}))$, put $\rho_0 := \min(p, 2/3) \ge \frac{2}{3} p$, $\eta_m := \frac{1}{2}$, and $q_\alpha := \frac{p}{450\ln(e r_{0, \alpha})}$, so $L = \rho_0 / q_\alpha \ge 300\ln(e r_{0, \alpha}) \ge 300$. Applying Lemma~(lem:park-pham)(1) yields
\begin{align*}
  \tau_{q_\alpha}(\cF_{0, \alpha})
  &\;\le\; \left(2 + \frac{260}{300\ln(e r_{0, \alpha})}\right)\frac{e^{M_{\rho_0}(\cF_{0, \alpha})} - 1}{300\ln(e r_{0, \alpha})} \\
  &\;<\; \frac{450\ln(e r_{0, \alpha})}{100\ln(e r_{0, \alpha})\ln 450}\,M_{\rho_0}(\cF_{0, \alpha}) \;<\; M_p(\cF_{0, \alpha}),
\end{align*}
since $(e^x - 1)/x$ increases on $(0, \infty)$. Thus
\[
  M_p(\cF_{0, \alpha}) \;\ge\; \tau_{p / K_{\mathrm{CS}}(\cF_{0, \alpha}; p)}(\cF_{0, \alpha}) \;\ge\; \tau_{p / K_{\mathrm{CS}}(\cF_0; p)}(\cF_{0, \alpha})
\]
holds for every $\alpha \in \cA$; summing over $\alpha \in \cA$ and choosing a $(p / K_{\mathrm{CS}}(\cF_0; p))$-optimal cover $\cG \subseteq 2^{\Vact(\cF_0)} \setminus \{\emptyset\}$ yields~(eq:cs71-bound).

### Sharpness, blowup, and phase-transition benchmarks

Four concrete hypergraph families calibrate Theorem~(thm:main-cover) and Corollary~(cor:spread-cs71) and certify the sharpness of our structural thresholds:

- *$W$ disjoint copies of perfect matchings $W \cdot \cF_{\mathrm{PM*}(m)$ ($m \ge 3$, $N_0 = m(2m - 1)W$, $N_{\mathrm{cc}} = m(2m - 1)$, $r_0 = m$, $\Delta_0 = (2m - 3)!!$, $q_0 = ((2m - 1)!!)^{-1/m} \sim \frac{e}{2m}$).} The uniform measure on the $W(2m - 1)!!$ copy-matchings is $(q_0, W)$-spread with $W = \tau_{q_0}^* = \tau_{q_0}$. Isolating vertex~$1$ in each copy gives $M_p(W \cdot \cF_{\mathrm{PM}}(m)) \le e(1 + o_m(1))\frac{-\ln(1 - p)}{q_0} W$ for all $p \in (0, 1)$, while component localization $N_{\mathrm{cc}} \le m(2m - 1)$ makes $K_*(W \cdot \cF_{\mathrm{PM}}(m)) \le 6{,}500\ln(m(2m - 1))\ln(e m)$ completely independent of $W$, yielding $\frac{2(-\ln(1 - p))}{3 q_0} W \le M_p(W \cdot \cF_{\mathrm{PM}}(m))$ for every $W \ge 1$ and $p \in [K_* q_0, 1)$. By contrast, Bell's optimal-rate Park--Pham bound~\cite{Bel23} recovers only $(2W)^{1/m}$, and Campos and Cheng~\cite[Theorem~1.2]{CC26} force $\delta < q_0$ for all $m \ge 1$, violating $q_0 < \delta$.

- *Complete multipartite $K_{b, \dots, b*^{(a)}$ and $1$-connected large-$M_p$ hub-plus-path witness.} On $K_{b, \dots, b}^{(a)}$ ($a \ge 2$, $N_{\mathrm{cc}} = a b$, $r_0 = a$), we have $W = \tau_{q_0}^* = \tau_{q_0} = \min(q_0 b, (q_0 b)^a)$; as $b \to \infty$ at $b p = -\ln(1 - (1 - e^{-1})^{1/r_0})$, the limit $M_p(K_{b, \dots, b}^{(r_0)}) \to 1$ certifies $K^*(1) = 1$, $K^*(2) \ge 1.5850$ (vs.\ $K_{\mathrm{sub}}(2) = 1.753$), $K^*(3) \ge 1.95349$ (vs.\ $K_{\mathrm{sub}}(3) = 2.362$), and $K^*(r_0) = \Omega(\ln r_0)$ (matching our bounded-/polynomial-degree and small-$M_p$ single-log bounds).

On a single edge $\{E_0\}$, Lemma~(lem:small-edge)(2)'s ratio $\Ex_{\mu_t}[w_q(\cK)] / (q B_t) = \frac{(1 + q/\lambda_t)^{r_0} - 1}{r_0(q/\lambda_t)}$ holds with exact equality. For any target $C_M \gg \ln(450\ln(e r_0))$, gluing $K_M^{(r_0)}$ ($M = \lceil e^{r_0^2} \rceil$) at one vertex to a loose path of $L_{\mathrm{path}} := \lceil C_M / p^{r_0} \rceil$ edges of size $r_0$ at $p = \frac{1}{10 M}$ produces a $1$-connected hypergraph $\cF_{\mathrm{hybrid}}(r_0, M, L_{\mathrm{path}})$ with $M_p \approx C_M \gg \ln(450\ln(e r_0))$, super-exponential $(N_{\mathrm{cc}}, \Delta_0, M_{\mathrm{cc}})$, and
\[
  \frac{\Ex_{\mu_t}[w_q(\cK)]}{q\,B_t} \;=\; \bigl(1 - O(10^{-r_0}/r_0!)\bigr)\,\frac{(1 + q/\lambda_t)^{r_0} - 1}{r_0(q/\lambda_t)}
\]
for all $t \in (0, p]$ (since disjoint edges force $\tau(Z) = 0$ in Lemma~(lem:small-edge)(1)), locking the ODE of Lemma~(lem:small-edge) to $(1 + o(1))\frac{r_0}{\ln r_0}$ even after small-$M_p$ component splitting.

- *Atom $K_M^{(k)* = \binom{[M]}{k}$ at $q_0 M = 3k$ ($1 \le k < M/3$).} The uniform measure is $(q_0, 3)$-spread and $y_{\{v\}} \equiv 1/k$ gives $\tau_{q_0}^*(K_M^{(k)}) = 3$, whereas Harris's inequality ($\prod_{S \in \cC}(1 - q_0^{|S|}) \ge \exp(-w_{q_0}(\cC)/(1 - q_0))$) plus Chernoff ($\Prb(\Bin(M, q_0) \le k) \le e^{-(2 - \ln 3)k}$) and a mixed cover give $(1 - q_0)(2 - \ln 3) k \le \tau_{q_0}(K_M^{(k)}) \le 2.5 k + 0.5 + O(k^2 / M)$, matching $M_p(K_M^{(k)}) \sim 3k\frac{-\ln(1 - p)}{q_0}$ ($p \gg q_0$) up to a constant while $\tau_{q_0}^*$ loses $\Theta(k)$.

- *Bipartite hard-core phase-transition gadget $\cH_{\mathrm{bip*}(a, b)$.} Let $L := E_0^L \sqcup L_{\mathrm{aux}}$ and $R := E_0^R \sqcup R_{\mathrm{aux}}$ be disjoint sets with $|E_0^L| = |E_0^R| = a$ and $|L_{\mathrm{aux}}| = |R_{\mathrm{aux}}| = b \ge a$, and set $V := L \sqcup R$ and $E_0 := E_0^L \sqcup E_0^R$. The hypergraph $\cH_{\mathrm{bip}}(a, b) := \{E_0\} \cup \bigl(\{\{x, y\} : x \in L,\; y \in R\} \setminus \{\{x, y\} : x \in E_0^L,\; y \in E_0^R\}\bigr)$ ($r_0 = 2a$, $\Delta_0 = a + b$) has partition function $Z_{\cH}(\lambda) = 2((1 + \lambda)^b - 1)(1 + \lambda)^a + (1 + \lambda)^{2a} - \lambda^{2a}$. At $\rho = 1/2$ ($\lambda = 1$), every vertex has $p_{\{v\}}^{\cH, 1/2} \to \frac{1}{4} = \frac{1}{2}\rho$ (with no heavy vertices), yet any straddling proper subset $J \subsetneq E_0$ satisfies $p_J^{\cH, 1/2} / (1/2)^{|J|} = (1 - 2^{-(r_0 - |J|)})(1 + o_{b - a}(1))\,2^{-(\Delta_0 - r_0 + 1)} \ll \beta^{|J|}$. This defeats Harris correlation, cluster expansion, and heavy-vertex peeling above $\rho_0 = \Omega(1/\Delta_0)$, certifying the necessity of Proposition~(prop:backward-tree)(b) once $\rho_0 \ge \frac{1}{2\Delta_0}$.

### Component-localized linear-in-\texorpdfstring{$K_*(\cH_0)$
{K*(H0)} hypergraph containers}

Combining the hard-core container algorithm of Campos and Samotij~\cite[Theorem~B]{CS26} with Theorem~(thm:main-cover)(a) and Lemma~(lem:thinning)(1)'s shrinking-map monotonicity transfers all four component-localized regimes of $K_*(\cH_0)$ directly to hypergraph containers---cancelling $-\ln(1 - K_* q)$ identically, sharpening~\cite[Theorem~F]{CS26} from quadratic $2 K^2$ to linear $\frac{3}{2} K_*$, cutting the bounded-$r_0$ fingerprint bound to $\frac{15}{2} r_0 q n / \delta$ without a $q < \delta < 1/2$ floor, and removing the $\log n$ factor from Campos and Cheng~\cite[Theorem~1.1]{CC26} across all bounded- and polynomial-degree hypergraphs with $M_{\mathrm{cc}} \le \exp(O((\ln(e r_0))^2))$.

**Proposition (Component-localized four-regime linear-in-$K_*(\cH_0)$ containers).** 
Let $V$ be a finite set of size $|V| = n \ge 1$, let $\cH \subseteq 2^V \setminus \{\emptyset\}$ be an $r$-bounded hypergraph ($r \ge 1$), and let $\cH_0 := \Min(\cH)$ have parameters $(N_{\mathrm{cc}}, r_0, \Delta_0, M_{\mathrm{cc}}, X_{\mathrm{cc}})$ and unified multiplier $K_* := K_*(\cH_0)$ as in~(eq:Kstar-def). For every $q > 0$ and every $\delta \in (0, 1]$, there exist $\cS \subseteq 2^V$ and maps $g : \cI(\cH) \to \cS$ and $f : \cS \to 2^V$ such that:

- For every $I \in \cI(\cH)$, $g(I) \subseteq I \subseteq f(g(I))$.

- For every $S \in \cS$ with $C := f(S)$, $|S| \le \frac{3 K_* q n}{2\delta}$, and whenever $K_* q \le \frac{2}{3}\delta$ the sharper bound $|S| \le K_* q |C \setminus S| + \frac{3 K_* q}{2\delta}|V \setminus C|$ holds.

- For every $S \in \cS$ with $C := f(S)$, there exists a cover $\cG \subseteq 2^{C \setminus S} \setminus \{\emptyset\}$ of $\cH[C]$ satisfying $w_q(\cG) \le \delta q |C \setminus S| \le \delta q |C|$.

**Proof.** 
Replace $\cH$ by $\cH_0$ ($\cI(\cH_0) = \cI(\cH)$). Put $p_{\mathrm{hc}} := K_* q > 0$ and $\delta_{\mathrm{hc}} := \frac{2}{3}\delta \in (0, 2/3]$. If $p_{\mathrm{hc}} > \delta_{\mathrm{hc}}$, then $\frac{3 K_* q}{2\delta} > 1$, so $g(I) := f(I) := I$ and $\cG := \emptyset$ satisfy~(a)--(c) trivially. Assume henceforth $0 < p_{\mathrm{hc}} \le \delta_{\mathrm{hc}} < 1$, and fix a linear order on $V$.

Given $I \in \cI(\cH_0)$, initialize $\cH^{(0)} := \cH_0$ and $S_0 := \emptyset$. At step $i \ge 0$, if some vertex $v \in V \setminus S_i$ has $\{v\} \notin \cH^{(i)}$ and $p_{\{v\}}^{\cH^{(i)}, p_{\mathrm{hc}}} < (1 - \delta_{\mathrm{hc}})p_{\mathrm{hc}}$, pick the least such $v_i$ and set $(S_{i+1}, \cH^{(i+1)}) := (S_i \cup \{v_i\}, \cH^{(i)} \cup \{E \setminus \{v_i\} : v_i \in E \in \cH^{(i)}\})$ if $v_i \in I$, and $(S_i, \cH^{(i)} \cup \{\{v_i\}\})$ if $v_i \notin I$. Upon termination at $J \le n$, output $S := S_J$ and $C := \{v \in V : \{v\} \notin \cH^{(J)}\}$.

By induction, $S_i \subseteq I \in \cI(\cH^{(i)})$ and running the algorithm on $S$ traces the identical trajectory, so $g(I) := S$ and $f(S) := C$ satisfy~(a). Tracking $P_i := \Prb(V_{p_{\mathrm{hc}}} \in \cI(\cH^{(i)}))$ yields $M_{p_{\mathrm{hc}}}(\cH^{(J)}) \ge |S|(-\ln(1 - \delta_{\mathrm{hc}}))$. At termination, $b_v(\cH^{(J)}, p_{\mathrm{hc}})$ equals $1$ on $V \setminus C$, $0$ on $S$, and at most $\delta_{\mathrm{hc}}$ on $C \setminus S$; by Lemma~(lem:hardcore)(3) and $\frac{-\ln(1 - p_{\mathrm{hc}})}{-\ln(1 - \delta_{\mathrm{hc}})} \le \frac{p_{\mathrm{hc}}}{\delta_{\mathrm{hc}}}$,
\[
  |S| \;\le\; \frac{3 K_* q}{2\delta}|V \setminus C| + K_* q |C \setminus S| \;\le\; \frac{3 K_* q n}{2\delta},
\]
proving~(b).

For~(c), put $C' := C \setminus S$. Vertices in $V \setminus C$ are blocked by singletons and vertices in $S$ are unconstrained in $\cI_V(\cH^{(J)})$ (every $E \in \cH^{(J)}$ meeting $S$ already has $E \setminus S \in \cH^{(J)}$), so $\mu_{p_{\mathrm{hc}}}^{\cH^{(J)}}$ restricts on $C'$ to $\mu_{p_{\mathrm{hc}}}^{\cH^{(J)}[C']}$ with $b_v(\cH^{(J)}[C'], p_{\mathrm{hc}}) \le \delta_{\mathrm{hc}}$ for every $v \in C'$.

Meanwhile, $\cH_{0, S} := \{E \setminus S : E \in \cH_0[C]\} \subseteq \cH^{(J)}[C'] \subseteq 2^{C'} \setminus \{\emptyset\}$ has rank at most $r_0$. By Lemma~(lem:thinning)(1) applied to $\psi(E) := E \setminus S$, its minimal antichain $\cM_S := \Min(\cH_{0, S})$ obeys $\Delta(\cM_S) \le \Delta(\cH_0)$, $N_{\mathrm{cc}}(\cM_S) \le N_{\mathrm{cc}}(\cH_0)$, and $M_{\mathrm{cc}}(\cM_S) \le M_{\mathrm{cc}}(\cH_0)$, whence $K_*(\cM_S) \le K_*(\cH_0) = K_*$ across all four regimes.

Finally, Lemma~(lem:hardcore)(3) gives $M_{p_{\mathrm{hc}}}(\cH_{0, S}) \le M_{p_{\mathrm{hc}}}(\cH^{(J)}[C']) \le (-\ln(1 - p_{\mathrm{hc}}))\,\delta_{\mathrm{hc}}\,|C'|$. Applying Theorem~(thm:main-cover)(a) at $p_{\mathrm{hc}} = K_* q \ge K_*(\cM_S) q$ and cancelling $-\ln(1 - p_{\mathrm{hc}}) > 0$ identically yields $\tau_q(\cH_{0, S}) \le \frac{3}{2}\delta_{\mathrm{hc}} q |C'| = \delta q |C \setminus S|$, and any minimum-$q$-weight cover $\cG \subseteq 2^{C \setminus S} \setminus \{\emptyset\}$ of $\cH_{0, S}$ covers $\cH[C]$.

## Verification and Acknowledgments

The language models Gemini 4 Carbon and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25362255>.

## References

- **[ACKRRS00]** N.~Alon, M.~Capalbo, Y.~Kohayakawa, V.~R\"odl, A.~Ruci\'nski, and E.~Szemer\'edi,
*Universality and tolerance*,
Proc.\ 41st IEEE Symposium on Foundations of Computer Science (2000), 14--21.

- **[Bel23]** T.~Bell,
*The Park--Pham theorem with optimal convergence rate*,
Electron.\ J.\ Combin.\ **30** (2023), no.~2, Paper No.~2.25, [arXiv:2210.03691](https://arxiv.org/abs/2210.03691).

- **[CC26]** M.~Campos and X.~Cheng,
*Containers meets Park--Pham*,
[arXiv:2612.07914](https://arxiv.org/abs/2612.07914) (2026).

- **[CMMR26]** M.~Campos, P.~Morris, R.~Morris, and O.~Riordan,
*Universality in random graphs via containers*,
[arXiv:2612.11595](https://arxiv.org/abs/2612.11595) (2026).

- **[CS26]** M.~Campos and W.~Samotij,
*Towards an optimal hypergraph container lemma*,
Combinatorica **46** (2026), Paper No.~24, [arXiv:2408.06617](https://arxiv.org/abs/2408.06617).

- **[CFNS17]** D.~Conlon, A.~Ferber, R.~Nenadov, and N.~\v{S}kori\'c,
*Almost-spanning universality in random graphs*,
Random Structures Algorithms **50** (2017), no.~3, 380--393.

- **[DKRR15]** D.~Dellamonica Jr., Y.~Kohayakawa, V.~R\"odl, and A.~Ruci\'nski,
*An improved upper bound on the density of universal random graphs*,
Random Structures Algorithms **46** (2015), no.~2, 274--299.

- **[ES91]** P.~Erd\H{o}s and J.~H.~Spencer,
*Lopsided Lov\'asz local lemma and Latin transversals*,
Discrete Appl.\ Math.\ **30** (1991), no.~2--3, 151--154.

- **[FKL19]** A.~Ferber, G.~Kronenberg, and K.~Luh,
*Optimal threshold for a random graph to be $2$-universal*,
Trans.\ Amer.\ Math.\ Soc.\ **372** (2019), no.~6, 4239--4262.

- **[FN18]** A.~Ferber and R.~Nenadov,
*Spanning universality in random graphs*,
Random Structures Algorithms **53** (2018), no.~4, 604--637.

- **[FKNP21]** K.~Frankston, J.~Kahn, B.~Narayanan, and J.~Park,
*Thresholds versus fractional expectation-thresholds*,
Ann.\ of Math.\ (2) **194** (2021), no.~2, 475--495.

- **[HZ26]** J.~Han and F.~Zhan,
*Universality thresholds in random graphs via polynomial transfer*,
[arXiv:2612.26620](https://arxiv.org/abs/2612.26620) (2026).

- **[Jan90]** S.~Janson,
*Poisson approximation for large deviations*,
Random Structures Algorithms **1** (1990), no.~2, 221--229.

- **[JKV08]** A.~Johansson, J.~Kahn, and V.~Vu,
*Factors in random graphs*,
Random Structures Algorithms **33** (2008), no.~1, 1--28.

- **[KK07]** J.~Kahn and G.~Kalai,
*Thresholds and expectation thresholds*,
Combin.\ Probab.\ Comput.\ **16** (2007), no.~3, 495--502.

- **[Le26]** L.~V.~H.~Le,
*Simultaneous rainbow and uncoloured spanning $1$-density universality in random $k$-uniform hypergraphs*,
Zenodo (2026), [doi:10.5281/zenodo.25365181](https://doi.org/10.5281/zenodo.25365181).

- **[LSz07]** L.~Lu and L.~Sz\'ekely,
*Using Lov\'asz local lemma in the space of random injections*,
Electron.\ J.\ Combin.\ **14** (2007), no.~1, Research Paper~63, 13~pp.

- **[Mon19]** R.~Montgomery,
*Spanning trees in random graphs*,
Adv.\ Math.\ **356** (2019), 106793.

- **[PP16]** O.~Parczyk and Y.~Person,
*Spanning structures and universality in sparse hypergraphs*,
Random Structures Algorithms **49** (2016), no.~4, 819--844, [arXiv:1504.02243](https://arxiv.org/abs/1504.02243).

- **[PP24]** J.~Park and H.~T.~Pham,
*A proof of the Kahn--Kalai conjecture*,
J.\ Amer.\ Math.\ Soc.\ **37** (2024), no.~1, 235--243.
