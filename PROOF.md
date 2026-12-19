# A δ-Free Polylogarithmic Cover-Probability Inequality and 1-Density Universality in Random Graphs and Hypergraphs

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/campos-morris-2612-11595-c4ab4903e>
- **Source problem:** arXiv:2612.11595
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25362255>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We prove a self-contained, $\delta$-free hypergraph cover-probability inequality: for every $r$-bounded hypergraph $\mathcal{F}$ on a finite set $V_0$ with $N = \max(2, |\bigcup_{E \in \mathcal{F}} E|)$ active vertices, every $q > 0$, and every $p \in (0, 1)$ satisfying $p \ge \min(30\,r, \allowbreak 4 \times 10^5 (\ln N)^2 \ln(e r))\,q$, the $p$-random subset $V_p \subseteq V_0$ is independent in $\mathcal{F}$ with probability at most $\exp(-2(-\ln(1-p))\tau_q(\mathcal{F})/(3q))$, and hence at most $\exp(-2p\tau_q(\mathcal{F})/(3q))$, where $\tau_q(\mathcal{F})$ denotes the minimum $q$-weight of a cover of $\mathcal{F}$. Bypassing container fingerprinting, the proof tracks a hard-core potential through $\gamma$-thinning, non-minimal cliff switching, and a two-rule decision tree. Combined with two pre-embedding lemmas of Campos, Morris, Morris, and Riordan, this resolves their spanning $1$-density universality conjecture in $G(n, p)$ and determines thresholds up to $n^{o(1)}$ for bounded-degree, bipartite, and $K_s$-free graphs. Without external preprints, it also yields hypergraph $1$-density universality, Poisson-rate lower tails, spread large deviations, progress on Question~7.1 of Campos and Samotij, and $\delta$-floor-free containers.

\setcounter{tocdepth}{1}

## Introduction and Main Results

A graph $G$ is *universal* for a family $\cH$ if $G$ contains a copy of every $H \in \cH$. Determining the threshold in the binomial random graph $G(n, p)$ for universality with respect to $n$-vertex graphs of maximum degree at most $\Delta$ has driven random-graph embedding theory for twenty-five years. Alon, Capalbo, Kohayakawa, R\"odl, Ruci\'nski, and Szemer\'edi~\cite{ACKRRS00} established almost-spanning universality for $p \gg (\log n / n)^{1/\Delta}$, Dellamonica, Kohayakawa, R\"odl, and Ruci\'nski~\cite{DKRR15} extended the same exponent to spanning graphs, and Conlon, Ferber, Nenadov, and \v{S}kori\'c~\cite{CFNS17} together with Ferber and Nenadov~\cite{FN18} reached $p \ge n^{-1/(\Delta-1)+o(1)}$ for almost-spanning graphs and $p \ge n^{-1/(\Delta-1/2)+o(1)}$ for spanning graphs. Outside the absorption milestones of Montgomery~\cite{Mon19} for spanning trees and Ferber, Kronenberg, and Luh~\cite{FKL19} for $\Delta = 2$, the $1/(\Delta - 1)$ exponent remained a stubborn barrier until Campos, Morris, Morris, and Riordan~\cite{CMMR26} introduced a container-based framework built on the Park--Pham threshold theorem~\cite{PP24} (confirming the Kahn--Kalai conjecture~\cite{KK07}; see also Frankston, Kahn, Narayanan, and Park~\cite{FKNP21}), the Lu--Sz\'ekely local lemma~\cite{LSz07}, and the hypergraph container machinery of Campos and Samotij~\cite{CS26} and Campos and Cheng~\cite{CC26}.

Campos, Morris, Morris, and Riordan~\cite[Theorem~1.3]{CMMR26} proved spanning universality in $G(n, p)$ down to the $2$-density threshold $p \ge n^{-1/m_2(H)+\varepsilon}$, yielding $p \ge n^{-2/(\Delta+2)+\varepsilon}$ for all bounded-degree graphs and $p \ge n^{-2/(\Delta+1)+\varepsilon}$ for bipartite bounded-degree graphs. They conjectured~\cite[Conjecture~5.1]{CMMR26} that the $2$-density $m_2(H)$ can be replaced by the $1$-density $m_1(H)$, which matches the $K_{\Delta+1}$-factor threshold of Johansson, Kahn, and Vu~\cite{JKV08} up to $n^{o(1)}$ and pins down the optimal universality exponent for every family closed under disjoint unions. As they showed in~\cite[Theorem~5.3]{CMMR26}, the sole obstruction to passing from $m_2(H)$ to $m_1(H)$ was the dependence on $\delta$ in the cover-probability inequality of Campos and Cheng~\cite[Theorem~1.2]{CC26}, which requires $0 < q < \delta < 1/2$ and $p \ge 2^{12}\delta^{-1}\log(1/\delta)(\log N)(\log r)\,q$ (restated with $(\log N)^2$ in~\cite[Theorem~2.1]{CMMR26}): at the $1$-density scale ($m = n$), the required $\delta' \approx \omega / (p n)$ shrinks polynomially in $n$ and even drops below $q$ whenever $\lambda > 2$.

### Main cover-probability inequality

Let $V_0$ be a finite set. For any hypergraph $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$, we write
\[
  \cI(\cF) := \{W \subseteq V_0 : E \nsubseteq W \text{ for all } E \in \cF\}
\]
for its family of independent sets. For $p \in [0, 1]$, let $V_p \subseteq V_0$ be the $p$-random subset retaining each element independently with probability $p$, and for $p \in (0, 1)$ define
\[
  M_p(\cF) := -\ln \Prb\bigl(V_p \in \cI(\cF)\bigr) \in [0, \infty),
\]
which is finite because $\emptyset \in \cI(\cF)$ has probability $(1-p)^{|V_0|} > 0$. A family $\cC \subseteq 2^{V_0} \setminus \{\emptyset\}$ *covers* $\cF$ if every $E \in \cF$ contains some $S \in \cC$. For $q > 0$, we define its *$q$-weight* $w_q(\cC) := \sum_{S \in \cC} q^{|S|}$ and the *minimum integral cover weight*
\[
  \tau_q(\cF) := \min\bigl\{w_q(\cC) : \cC \subseteq 2^{V_0} \setminus \{\emptyset\} \text{ covers } \cF\bigr\},
\]
with $\tau_q(\emptyset) := 0$. We write $\rank(\cF) := \max\{|E| : E \in \cF\}$ (with $\rank(\emptyset) := 0$), call $\cF$ *$r$-bounded* if $\rank(\cF) \le r$, and denote its active vertex set by $\Vact(\cF) := \bigcup_{E \in \cF} E \subseteq V_0$.

**Theorem ($\delta$-free cover-probability inequality).** 
Set $C_0 := 4 \times 10^5$. Let $V_0$ be a finite set, let $r \ge 1$ be an integer, and let $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$ be an $r$-bounded hypergraph with $N := \max\bigl(2, |\Vact(\cF)|\bigr)$. For every $q > 0$ and every $p \in (0, 1)$ satisfying
\begin{equation}
  p \;\ge\; \min\Bigl(30\,r,\; C_0\,(\ln N)^2 \ln(e r)\Bigr)\,q,
\end{equation}
we have
\begin{equation}
  M_p(\cF) \;\ge\; \frac{2\bigl(-\ln(1 - p)\bigr)}{3\,q}\,\tau_q(\cF) \;\ge\; \frac{2\,p}{3\,q}\,\tau_q(\cF),
\end{equation}
or equivalently $\Prb\bigl(V_p \in \cI(\cF)\bigr) \le (1 - p)^{\frac{2}{3q}\tau_q(\cF)} \le \exp\bigl(-\frac{2p}{3q}\tau_q(\cF)\bigr)$.

Theorem~(thm:main-cover) eliminates both the $\delta^{-1}\log(1/\delta)$ blowup and the $q < \delta < 1/2$ restriction from Campos and Cheng~\cite[Theorem~1.2]{CC26}. In particular, whenever $p \ge C_0(\ln N)^2 \ln(er)\,q$ (so~(eq:main-cover-hyp) holds) and $\tau_q(\cF) \ge \frac{3}{2}\delta q |V_0|$ for any $\delta > 0$ (and a fortiori under the hypothesis $\tau_q(\cF) \ge 4\delta q |V_0|$ of Campos and Cheng~\cite[Conjecture~1.3]{CC26} and Campos, Morris, Morris, and Riordan~\cite[Conjecture~5.2]{CMMR26}), it follows directly from~(eq:main-cover-bound) that $\Prb(V_p \in \cI(\cF)) \le (1-p)^{\delta|V_0|} \le e^{-\delta p|V_0|}$.

### Spanning \texorpdfstring{$1$
{1}-density universality in \texorpdfstring{$G(n, p)$}{G(n, p)}}

For a $k$-uniform hypergraph (or *$k$-graph*) $H$ with $k \ge 2$ (simple graphs corresponding to $k = 2$), define its *$1$-density* and *$k$-density* (with $\max \emptyset := 0$) by
\begin{equation}
\begin{aligned}
  m_1(H) &:= \max\left\{\frac{e(F)}{v(F) - 1} : F \subseteq H,\; v(F) \ge 2\right\}, \\
  m_{(k)}(H) &:= \max\left\{\frac{e(F) - 1}{v(F) - k} : F \subseteq H,\; e(F) \ge 2\right\},
\end{aligned}
\end{equation}
so that $m_{(2)}(H) = m_2(H)$ for every simple graph $H$ with $e(H) \ge 2$. Write $t_{r-1}(v)$ for the number of edges in the $(r-1)$-partite Tur\'an graph $T(v, r-1)$ on $v$ vertices. Combining Theorem~(thm:main-cover) with the pre-embedding and fragment-cover lemmas of Campos, Morris, Morris, and Riordan~\cite{CMMR26} settles their Conjecture~5.1 (Theorem~(thm:spanning)(a)), and pairing Theorem~(thm:spanning)(a) with self-contained extremal $1$-density calculations and first-moment lower bounds pins down the sharp spanning thresholds up to $n^{o(1)}$ for bounded-degree, bipartite, and $K_r$-free graphs (Theorem~(thm:spanning)(b)).

**Theorem (Spanning $1$-density universality and sharp thresholds).** \hfill

- \textup{(Spanning $1$-density universality.)} Let $\Delta \ge 2$, $\lambda \ge 1$, and $\varepsilon > 0$ be fixed. Whenever $p = p(n) \in [0, 1]$ obeys $p(n) \ge \min(1,\, n^{-1/\lambda + \varepsilon})$, with high probability as $n \to \infty$ the random graph $G(n, p)$ contains a copy of every $n$-vertex simple graph $H$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$.

- \textup{(Sharp bounded-degree, bipartite, and $K_r$-free thresholds.)} Fix $\Delta \ge 2$ and $\varepsilon > 0$.

- If $p \ge n^{-2/(\Delta + 1) + \varepsilon}$, then with high probability $G(n, p)$ contains every $n$-vertex simple graph $H$ with $\Delta(H) \le \Delta$; conversely, if $p \ll n^{-2/(\Delta + 1)}$, then with high probability $G(n, p)$ contains no spanning $K_{\Delta+1}$-factor.

- If $p \ge n^{-(2\Delta - 1)/\Delta^2 + \varepsilon}$, then with high probability $G(n, p)$ contains every $n$-vertex bipartite graph $H$ with $\Delta(H) \le \Delta$; conversely, if $p \ll n^{-(2\Delta - 1)/\Delta^2}$, then with high probability $G(n, p)$ contains no spanning $K_{\Delta, \Delta}$-factor.

- For every integer $r \ge 3$, define
\begin{align*}
  \lamKr(r, \Delta) &:= \sup\bigl\{m_1(H) : H \text{ is } K_r\text{-free},\; \Delta(H) \le \Delta\bigr\}, \\
  \lamTur(r, \Delta) &:= \max_{v \ge 2} \frac{\min\bigl(t_{r-1}(v), \lfloor \Delta v / 2 \rfloor\bigr)}{v - 1}.
\end{align*}
Then $\lamKr(r, \Delta)$ is attained by a finite $K_r$-free graph $F_{r,\Delta}^*$ on $2 \le v \le 2\Delta$ vertices, $v_{\mathrm{T}} := v_{\mathrm{T}}(r, \Delta) := v_0 + \ind[2 \nmid \Delta v_0]$ with $v_0 := \lceil \frac{(r-1)\Delta}{r-2} \rceil$ is the unique maximizer in $\lamTur(r, \Delta)$, and
\begin{equation}
  \frac{\Delta^2}{2\Delta - 1} \;\le\; \lamKr(r, \Delta) \;\le\; \lamTur(r, \Delta) \;=\; \frac{\Delta\,v_{\mathrm{T}}}{2(v_{\mathrm{T}} - 1)} \;\le\; \frac{(r-1)\Delta^2}{2\bigl((r-1)\Delta - (r-2)\bigr)}.
\end{equation}
If $p \ge n^{-1/\lamKr(r, \Delta) + \varepsilon}$, then with high probability $G(n, p)$ contains every $n$-vertex $K_r$-free graph $H$ with $\Delta(H) \le \Delta$, whereas for $p \ll n^{-1/\lamKr(r, \Delta)}$ it fails with high probability to contain the spanning $F_{r,\Delta}^*$-factor. Moreover, equality $\lamKr(r, \Delta) = \lamTur(r, \Delta)$ holds whenever $\Delta \le r - 2$, $(r-2) \mid \Delta$ (covering all $r = 3$), $\lfloor \Delta/(r-2) \rfloor \in \{1, 2\}$, or $\Delta \equiv -1 \pmod{r-2}$ with $2 \nmid \Delta v_0$. By contrast, strict inequality $\lamKr(r, \Delta) < \lamTur(r, \Delta)$ holds for every $r \ge 4$ and every even $q \ge 4$ at $\Delta = (r-2)(q+1) - 1$, with unique minimal counterexample $(r, \Delta) = (4, 9)$ (minimizing both $\Delta$ and $r + \Delta$), where $\lamKr(4, 9) = \frac{24}{5} < \frac{63}{13} = \lamTur(4, 9)$.

### Self-contained consequences for hypergraphs, lower tails, and containers

The next three corollaries follow directly from Theorem~(thm:main-cover) without invoking any external preprints. Throughout Corollaries~(cor:hypergraph-univ) and~(cor:lower-tails), keep $C_0 := 4 \times 10^5$ and, for integers $k \ge 2$, $\Delta \ge 1$, and $\alpha \in (0, 1]$, set
\[
  K_1(k, \Delta) := 16\,\Delta\,(k - 1)!\,11^k,
  \quad
  C_{k, \Delta} := C_0\,k^2(k + 1)\,K_1(k, \Delta),
  \quad
  C_{k, \Delta, \alpha} := C_{k, \Delta}\,\alpha^{-(k - 1)}.
\]

**Corollary (Almost-spanning hypergraph universality).** 
Fix integers $k \ge 2$ and $\Delta \ge 1$, and reals $\lambda > 0$, $\eta \in (0, 1)$, and $\alpha \in (0, 1]$. Put
\[
  n_0(k, \Delta, \eta, \alpha) := \max\!\left(3,\; \Delta,\; \left\lceil \exp\!\left(\sqrt{\frac{3(\Delta + 2)}{C_0\,k(k + 1)\,\eta\,\alpha}}\right) \right\rceil\right).
\]
For every $n \ge n_0(k, \Delta, \eta, \alpha)$ and every $p \in [0, 1]$ with $p \ge \min\bigl(1,\, C_{k, \Delta, \alpha}(\ln n)^3 n^{-1/\lambda}\bigr)$, the random $k$-graph $G \sim G^{(k)}(n, p)$ satisfies, with probability at least $1 - \exp\bigl(-\frac{1}{3}C_0 k(k+1)\eta\alpha\,n(\ln n)^3\bigr)$, that simultaneously for every vertex subset $U \subseteq [n]$ of size $|U| \ge \alpha n$, the induced sub-hypergraph $G[U]$ contains a copy of every $k$-graph $H$ on at most $(1 - \eta)|U|$ vertices with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$. In particular:

- \textup{(Loose $k$-uniform hyperforests at $\lambda = \frac{1}{k-1}$.)} At $p \ge \min\bigl(1,\, C_{k, \Delta, \alpha}(\ln n)^3 n^{-(k-1)}\bigr)$, with high probability every $G[U]$ ($|U| \ge \alpha n$) contains every loose $k$-uniform hyperforest on at most $(1-\eta)|U|$ vertices with $\Delta(H) \le \Delta$, matching the single-edge isolation scale $n^{-(k-1)}\ln n$ up to $(\ln n)^2$.

- \textup{(Exact bounded-degree $k$-graph threshold.)} Let $v_0 \ge k$ be the largest integer with $\binom{v_0 - 1}{k - 1} \le \Delta$, and set $v_1 := k\lceil (v_0 + 1)/k \rceil$. Then $\lambda_{\max}(k, \Delta) := \max_{H : \Delta(H) \le \Delta} m_1(H)$ equals
\begin{equation}
  \lambda_{\max}(k, \Delta) \;=\; \max\!\left(\frac{\binom{v_0}{k}}{v_0 - 1},\; \max_{v_0 + 1 \le v \le v_1} \frac{\lfloor \Delta v / k \rfloor}{v - 1}\right) \;\le\; \frac{\Delta\,v_0}{k(v_0 - 1)} \;\le\; \frac{\Delta}{k - 1},
\end{equation}
with $\lambda_{\max}(k, \Delta) = \frac{\Delta m}{k(m-1)}$ whenever $\Delta = \binom{m-1}{k-1}$, and is attained by a finite $k$-graph $F^*$ with $\Delta(F^*) \le \Delta$. At $p \ge \min\bigl(1,\, C_{k, \Delta, \alpha}(\ln n)^3 n^{-1/\lambda_{\max}(k, \Delta)}\bigr)$, with high probability every $G[U]$ ($|U| \ge \alpha n$) is universal for all $k$-graphs on at most $(1-\eta)|U|$ vertices with $\Delta(H) \le \Delta$, whereas for $p = o(n^{-1/\lambda_{\max}(k, \Delta)})$ the random $k$-graph $G^{(k)}(n, p)$ omits with high probability an almost-spanning $F^*$-factor. For all $k \ge 3$, this improves the exponent $1/\Delta$ of Parczyk and Person~\cite{PP16} by a factor of at least $k - 1$ (and asymptotically $k$ as $\Delta \to \infty$) and determines the optimal exponent up to $(\ln n)^3$.

For any $k$-graph $H$ with $e(H) \ge 1$, integer $n \ge 1$, and real $\tilde{q} > 0$, let $\Phi_H(n, \tilde{q}) := \min\{n^{v(F)} \tilde{q}^{e(F)} : F \subseteq H,\; e(F) \ge 1\}$ denote Janson's functional~\cite{Jan90}, and set
\[
  c_{k, \Delta, \eta}^{\mathrm{Pois}} := \frac{2\,\eta}{3\,k\,K_1(k, \Delta)},
  \qquad
  c_{k, \eta}^{\mathrm{J}} := \frac{2}{3}\,C_0\,k(k + 1)\,\eta \;=\; c_{k, \Delta, \eta}^{\mathrm{Pois}}\,C_{k, \Delta}.
\]

**Corollary (Individual and universal lower tails).** 
Fix integers $k \ge 2$ and $\Delta \ge 1$, and $\eta \in (0, 1)$. For $n \ge 3$ and $p \in (0, 1]$, put $\tilde{q} := \frac{p}{C_{k, \Delta}(\ln n)^3}$.

- \textup{(Individual Janson-type upper bound and Harris lower bound.)} For every $k$-graph $H$ with $v(H) \le (1 - \eta)n$, $\Delta(H) \le \Delta$, and $e(H) \ge 1$, and every $p \in (0, 1]$ with $\Phi_H(n, \tilde{q}) \ge n$ (in particular, whenever $p \ge C_{k, \Delta}(\ln n)^3 n^{-1/m_1(H)}$),
\begin{equation}
  \Prb\bigl(H \not\subseteq G^{(k)}(n, p)\bigr) \;\le\; \exp\!\Bigl(-c_{k, \eta}^{\mathrm{J}}\,(\ln n)^3\,\Phi_H(n, \tilde{q})\Bigr) \;=\; \exp\!\left(-c_{k, \Delta, \eta}^{\mathrm{Pois}}\,\frac{p}{\tilde{q}}\,\Phi_H(n, \tilde{q})\right).
\end{equation}
Conversely, for every $p \in (0, 1/2]$ and every $F_* \subseteq H$ with $e(F_*) \ge 1$, we have $\Prb\bigl(H \not\subseteq G^{(k)}(n, p)\bigr) \ge \exp(-2\Phi_H(n, p)) \ge \exp(-2n^{v(F_*)}p^{e(F_*)})$.

- \textup{(Simultaneous universal lower tail across the $m_1$-to-$m_{(k)}$ window.)} Let $\lambda_1 \ge \frac{1}{k - 1}$ and $\lambda_k \ge 0$, and let $\cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k)$ be the set of all $k$-graphs $H$ on at most $(1 - \eta)n$ vertices with $\Delta(H) \le \Delta$, $m_1(H) \le \lambda_1$, and $m_{(k)}(H) \le \lambda_k$. For every $n \ge n_0(k, \Delta, \eta) := \max\bigl(3, \Delta, \lceil \exp(\sqrt{\frac{3(\Delta+1)}{C_0 k(k+1)\eta}}) \rceil\bigr)$ and every $p \in (0, 1]$ with $p \ge C_{k, \Delta}(\ln n)^3 n^{-1/\lambda_1}$:

- If $\lambda_k > \lambda_1$ and $C_{k, \Delta}(\ln n)^3 n^{-1/\lambda_1} \le p < C_{k, \Delta}(\ln n)^3 n^{-1/\lambda_k}$, then
\begin{equation}
  \Prb\Bigl(\exists H \in \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k),\; H \not\subseteq G^{(k)}(n, p)\Bigr) \;\le\; \exp\!\left(-\frac{c_{k, \eta}^{\mathrm{J}}}{2}\,(\ln n)^3\,n\,\bigl(n\,\tilde{q}^{\lambda_1}\bigr)^\beta\right),
\end{equation}
where $\beta := \frac{(k-1)\lambda_k - 1}{\lambda_k - \lambda_1} > 0$.

- If $\lambda_k \le \lambda_1$ or $p \ge C_{k, \Delta}(\ln n)^3 n^{-1/\lambda_k}$, then the polylogarithmic factor cancels identically in the exponent:
\begin{equation}
  \Prb\Bigl(\exists H \in \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k),\; H \not\subseteq G^{(k)}(n, p)\Bigr) \;\le\; \exp\!\left(-\frac{c_{k, \Delta, \eta}^{\mathrm{Pois}}}{2}\,n^k p\right).
\end{equation}

For a hypergraph $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$ and $q_0 > 0$, define the *minimum fractional cover weight*
\[
  \tau_{q_0}^*(\cF) := \inf\left\{\sum_{\emptyset \neq S \subseteq V_0} y_S\,q_0^{|S|} : y_S \ge 0,\; \sum_{\emptyset \neq S \subseteq E} y_S \ge 1 \text{ for all } E \in \cF\right\},
\]
with $\tau_{q_0}^*(\emptyset) := 0$. For $\cF \neq \emptyset$ and $W > 0$, a probability measure $\mu$ on $\cF$ is *$(q_0, W)$-spread* if $\mu(\{E \in \cF : S \subseteq E\}) \le W^{-1} q_0^{|S|}$ for every nonempty $S \subseteq V_0$.

**Corollary (Spread large deviations and Question~7.1).** 
Let $V_0$ be a finite set, let $\cF \subseteq 2^{V_0} \setminus \{\emptyset\}$ be an $r$-bounded hypergraph ($r \ge 1$), and set $N := \max(2, |\Vact(\cF)|)$ and $C_0 := 4 \times 10^5$.

- For every $q_0 > 0$ and every $p \in (0, 1)$ satisfying $p \ge \min\bigl(30\,r,\; C_0(\ln N)^2 \ln(e r)\bigr)\,q_0$,
\begin{equation}
  M_p(\cF) \;\ge\; \frac{2\bigl(-\ln(1 - p)\bigr)}{3\,q_0}\,\tau_{q_0}(\cF) \;\ge\; \frac{2\bigl(-\ln(1 - p)\bigr)}{3\,q_0}\,\tau_{q_0}^*(\cF) \;\ge\; \frac{2\,p}{3\,q_0}\,\tau_{q_0}^*(\cF).
\end{equation}
In particular, if $\cF \neq \emptyset$ supports a $(q_0, W)$-spread probability measure ($W > 0$), then $\tau_{q_0}^*(\cF) \ge W$ and $\Prb(V_p \in \cI(\cF)) \le (1-p)^{\frac{2}{3q_0}W} \le \exp(-\frac{2p}{3q_0}W)$.

- Set $K(N, r) := \min\bigl(2\,r,\; C_0(\ln N)^2 \ln(e r)\bigr)$ and $K_{\mathrm{poly}}(N, r) := C_0(\ln N)^2 \ln(e r)$. For every $p \in [0, 1]$, there exists a cover $\cG \subseteq 2^{\Vact(\cF)} \setminus \{\emptyset\}$ of $\cF$ satisfying
\begin{equation}
  \Prb\bigl(\cF[V_p] = \emptyset\bigr) \;\le\; \exp\!\bigl(-w_{p / K(N, r)}(\cG)\bigr),
\end{equation}
and for $p \in (0, 1)$ at scale $q_* := p / K_{\mathrm{poly}}(N, r)$ the stronger bound
\[
  \Prb\bigl(\cF[V_p] = \emptyset\bigr) \;\le\; \exp\!\left(-\frac{2}{3}\,K_{\mathrm{poly}}(N, r)\,w_{q_*}(\cG)\right)
\]
holds. Thus $K(N, r) = O_A((\ln r)^3)$ whenever $N \le r^A$ (exponentially improving the $O(r^2)$ bound of Campos and Samotij~\cite[Proposition~1.1]{CS26}), while unconditionally $K(N, r) \le 2r$ improves $O(r^2)$ to linear $2r$ across all $(N, r)$ and $p \in [0, 1]$.

In Proposition~(prop:linear-container), we also combine Theorem~(thm:main-cover) with a short self-contained proof of Theorem~B of Campos and Samotij~\cite{CS26}. Whereas Campos and Cheng~\cite[Theorem~1.1 and Appendix~A]{CC26} already achieve polylogarithmic and linear-$r$ fingerprint bounds under $0 < q < \delta < 1/2$, Proposition~(prop:linear-container) removes the $q < \delta < 1/2$ floor, records the sharper container-interior split, and sharpens the quadratic reduction of Campos and Samotij~\cite[Theorem~F]{CS26} to a linear factor directly from their Theorem~B and Theorem~(thm:main-cover).

### Architecture of the proof

The proof of Theorem~(thm:main-cover) bypasses container fingerprinting altogether and instead tracks a single hard-core potential directly across a sequence of gradual rank-shrinking rounds. Reparametrizing density by $u = -\ln(1 - \rho)$ identifies the derivative of $h_{\cH}(u) := M_{1-e^{-u}}(\cH)$ with the expected number of blocked vertices $B_\rho(\cH)$ under the hard-core measure $\mu_\rho^{\cH}$, while the chain rule of relative entropy gives $M_\rho(\cH) \le -\ln(1-\rho)\,B_\rho(\cH)$ and therefore a nonnegative normalized slack $\tD(\cH, \rho) := B_\rho(\cH) - \frac{M_\rho(\cH)}{-\ln(1-\rho)}$ (Lemma~(lem:hardcore)). A single 1D Mean Value Theorem step extracts an initial density $\rho_0 \in (0, 2/3)$ with $B_{\rho_0}(\cF) \le \frac{10}{9}\frac{M_p(\cF)}{-\ln(1-p)}$, while two elementary boundary estimates close the extremes: a pathwise bijection bounds $\tau_q$ by $q B_t$ once edges are small (Lemma~(lem:small-edge), settling both the $30 r q$ branch and the base of the rank induction), and a uniform-sprinkle Park--Pham argument handles $M_{\rho_0}(\cF) \le 1/50$ (Lemma~(lem:park-pham)).

In the main regime, each round shrinks the active edge-size threshold from $k_i$ to $k_{i+1} = \lfloor (1 - 1/\ln N)k_i \rfloor$ over $T_{\mathrm{sub}} = \lceil \ln N \rceil$ sub-steps. Every sub-step applies $\gamma$-thinning to $\mu_{\rho_t}^{\cH}$ (Lemma~(lem:thinning), increasing $\tD$ by at most $\frac{\gamma}{1-\gamma} B_{\rho_t}$), pays off all $c$-routable edges and non-minimal $c$-cliffs via a global $(Z_I, T_{\mathrm{diff}})$ injection (Lemma~(lem:cliff-switching)) so that every surviving top-window edge has all proper subsets of size at least $k_{i+1}$ uniformly $c$-bad (Lemma~(lem:uniform-bad)), and executes a $2$-rule decision tree (Theorem~(thm:outer-tree)) whose potential $\alpha B + \lambda_D \tD$ pays for stripped singletons with unit gain while Theorem~(thm:outer-tree)(c) (with the constants of Section~(sec:backward)) contracts each surviving edge's probability below $e^{-1.35 k_i}$ per sub-step. Telescoping this potential across all rounds by backward induction (Proposition~(prop:backward-ind)) establishes Theorem~(thm:main-cover). Section~(sec:spanning) then deduces Theorem~(thm:spanning), isolating Lemmas~2.9 and~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} in Subsection~(subsec:cmmr-deduction) as the sole external-preprint dependency of the paper, and Sections~(sec:hypergraph-univ)--(sec:spread-containers) prove Corollaries~(cor:hypergraph-univ)--(cor:spread-cs71) and Proposition~(prop:linear-container) from first principles.

**Remark (Note added).** 
In December 2026 (submitted December 16, 2026), Jie Han and Feihao Zhan~\cite{HZ26} independently resolved Conjecture~5.1 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} (spanning $1$-density universality for graphs, together with sharper logarithmic factors for graph universality thresholds) by a different method based on polynomial transfer. Our proof is independent and elementary: it proves the general $\delta$-free hypergraph cover-probability engine of Theorem~(thm:main-cover) (computer-verified in Lean with zero external axioms), deduces Theorem~(thm:spanning)(a) from Lemmas~2.9 and~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26}, and establishes the self-contained consequences for random hypergraph universality, Poisson-rate lower tails, spread large deviations, Question~7.1 of Campos and Samotij~\cite{CS26}, and $\delta$-floor-free containers (Corollaries~(cor:hypergraph-univ)--(cor:spread-cs71) and Proposition~(prop:linear-container)).

## Hard-Core Calculus, Small-Edge Bound, Park--Pham Floor, and \texorpdfstring{$\gamma$
{gamma}-Thinning Drift}

Throughout Sections~(sec:primitives)--(sec:backward), fix a finite set $V$, an integer $j \ge 0$, and a hypergraph $\cH \subseteq 2^V \setminus \{\emptyset\}$. We write $\binom{|V|}{\le j} := \sum_{b=0}^{j} \binom{|V|}{b}$ and $\Min(\cA) := \{A \in \cA : \text{no } A' \in \cA \text{ satisfies } A' \subsetneq A\}$ for the antichain of inclusion-minimal elements of a finite family $\cA$. For $\rho \in (0, 1)$, denote by $\pi_\rho^V := \mathrm{Ber}(\rho)^{\otimes V}$ the product-Bernoulli distribution on $2^V$ with point masses $\pi_\rho^V(Y) := \rho^{|Y|}(1 - \rho)^{|V| - |Y|}$. Setting $\lambda_\rho := \frac{\rho}{1 - \rho} > 0$, the hard-core partition function $Z_{\cH}(\lambda_\rho) := \sum_{Y \in \cI(\cH)} \lambda_\rho^{|Y|} \ge 1$ defines the hard-core measure $\mu_\rho^{\cH}(Y) := \lambda_\rho^{|Y|} / Z_{\cH}(\lambda_\rho)$ on $\cI(\cH)$. Because $\pi_\rho^V(Y) = (1 - \rho)^{|V|} \lambda_\rho^{|Y|}$, the law $\mu_\rho^{\cH}$ is the conditional distribution of a $\pi_\rho^V$-random subset given $\cI(\cH)$, and $e^{-M_\rho(\cH)} = (1 - \rho)^{|V|} Z_{\cH}(\lambda_\rho)$.

For $Y \in \cI(\cH)$, define the *blocked vertex set* $U_{\cH}(Y) := \{u \in V \setminus Y : Y \cup \{u\} \notin \cI(\cH)\}$. For any $I \subseteq V$, set $p_I^{\cH, \rho} := \Prb_{Y \sim \mu_\rho^{\cH}}(I \subseteq Y)$; for $v \in V$, put $b_v(\cH, \rho) := \Prb_{Y \sim \mu_\rho^{\cH}}(v \in U_{\cH}(Y))$,
\begin{equation}
  B_\rho(\cH) := \sum_{v \in V} b_v(\cH, \rho) = \Ex_{Y \sim \mu_\rho^{\cH}}\bigl[|U_{\cH}(Y)|\bigr] \ge 0,
  \qquad
  \tD(\cH, \rho) := B_\rho(\cH) - \frac{M_\rho(\cH)}{-\ln(1 - \rho)}.
\end{equation}
When $\cH = \emptyset$, we have $\mu_\rho^\emptyset = \pi_\rho^V$ and $B_\rho(\emptyset) = M_\rho(\emptyset) = \tD(\emptyset, \rho) = 0$. For $x \in [0, 1]$ and $y \in (0, 1)$, let $\dKL(x \,\|\, y) := x\ln\frac{x}{y} + (1 - x)\ln\frac{1 - x}{1 - y}$ with $0 \ln 0 := 0$.

A natural first attempt to relate $M_\rho(\cH)$ and $B_\rho(\cH)$ would ask whether $\rho \mapsto B_\rho(\cH)$ is nondecreasing (which would make $u \mapsto M_{1 - e^{-u}}(\cH)$ convex). That fails even on a star: for $K_{1, 100}$, $B_\rho(K_{1, 100})$ exceeds $1.134$ (reaching approximately $1.1349$) at $\lambda_\rho = 0.02$ before decreasing to $1$ as $\rho \to 1$. Nevertheless, the chain rule of relative entropy yields the weaker star-shaped inequality $M_\rho(\cH) \le -\ln(1-\rho)\,B_\rho(\cH)$, which suffices for both slope monotonicity and the Mean Value Theorem extractions in Lemma~(lem:small-edge) and the proof of Theorem~(thm:main-cover).

**Lemma.** 
For every finite set $V$, every hypergraph $\cH \subseteq 2^V \setminus \{\emptyset\}$, and every $\rho \in (0, 1)$:

- For every $v \in V$, $b_v(\cH, \rho) = 1 - p_{\{v\}}^{\cH, \rho}/\rho \in [0, 1]$ (in particular, $p_{\{v\}}^{\cH, \rho} \le \rho$), and $B_\rho(\cH) = |V| - \Ex_{\mu_\rho^{\cH}}[|Y|]/\rho$.

- $\frac{d}{d\rho} M_\rho(\cH) = \frac{B_\rho(\cH)}{1 - \rho}$. Equivalently, the function $h_{\cH}(u) := M_{1 - e^{-u}}(\cH)$ is differentiable on $(0, \infty)$ with $h_{\cH}'(u) = B_{1 - e^{-u}}(\cH)$.

- $M_\rho(\cH) \le -\ln(1 - \rho)\,B_\rho(\cH)$, so $0 \le \tD(\cH, \rho) \le B_\rho(\cH)$, and the map $\rho \mapsto \frac{M_\rho(\cH)}{-\ln(1 - \rho)}$ is nondecreasing on $(0, 1)$.

**Proof.** 
To prove~(1), fix $v \in V$ and partition $\cI(\cH)$ into $\cI_v^{\mathrm{in}} := \{Y \in \cI(\cH) : v \in Y\}$, $\cI_v^{\mathrm{free}} := \{Y \in \cI(\cH) : v \notin Y,\, Y \cup \{v\} \in \cI(\cH)\}$, and $\cI_v^{\mathrm{blk}} := \{Y \in \cI(\cH) : v \in U_{\cH}(Y)\}$. Because $\cI(\cH)$ is downward-closed, $Y \mapsto Y \setminus \{v\}$ is a bijection from $\cI_v^{\mathrm{in}}$ onto $\cI_v^{\mathrm{free}}$ satisfying $\mu_\rho^{\cH}(Y) = \lambda_\rho\,\mu_\rho^{\cH}(Y \setminus \{v\})$. Hence $\mu_\rho^{\cH}(\cI_v^{\mathrm{free}}) = \frac{1 - \rho}{\rho} p_{\{v\}}^{\cH, \rho}$, and summing the three parts gives
\[
  1 \;=\; p_{\{v\}}^{\cH, \rho} + \frac{1 - \rho}{\rho}\,p_{\{v\}}^{\cH, \rho} + b_v(\cH, \rho) \;=\; \frac{p_{\{v\}}^{\cH, \rho}}{\rho} + b_v(\cH, \rho),
\]
so $b_v(\cH, \rho) = 1 - p_{\{v\}}^{\cH, \rho}/\rho \in [0, 1]$. Summing over $v \in V$ yields $B_\rho(\cH) = |V| - \Ex_{\mu_\rho^{\cH}}[|Y|]/\rho$.

For~(2), differentiate $M_\rho(\cH) = -|V|\ln(1 - \rho) - \ln Z_{\cH}(\lambda_\rho)$ using $d\lambda_\rho/d\rho = (1 - \rho)^{-2}$ and $\frac{d}{d\lambda_\rho}\ln Z_{\cH}(\lambda_\rho) = \Ex_{\mu_\rho^{\cH}}[|Y|]/\lambda_\rho$, giving
\[
  \frac{d}{d\rho} M_\rho(\cH) \;=\; \frac{|V|}{1 - \rho} - \frac{\Ex_{\mu_\rho^{\cH}}[|Y|]}{\rho(1 - \rho)} \;=\; \frac{B_\rho(\cH)}{1 - \rho}.
\]
Setting $t(u) := 1 - e^{-u} \in (0, 1)$ gives $t'(u) = 1 - t(u)$, so the chain rule yields $h_{\cH}'(u) = B_{1 - e^{-u}}(\cH)$.

For~(3), if $|V| = 0$ the claim is trivial; otherwise enumerate $V = \{v_1, \dots, v_n\}$, and set $V_{<k} := \{v_1, \dots, v_{k-1}\}$ and $V_{\ge k} := \{v_k, \dots, v_n\}$. Since $\mu_\rho^{\cH}(Y) / \pi_\rho^V(Y) = e^{M_\rho(\cH)}$ for each $Y \in \cI(\cH)$, applying the relative-entropy chain rule against $\pi_\rho^V = \bigotimes_{k=1}^n \mathrm{Ber}(\rho)$ gives
\begin{equation}
  M_\rho(\cH) \;=\; \DKL\bigl(\mu_\rho^{\cH} \,\big\|\, \pi_\rho^V\bigr) \;=\; \sum_{k=1}^{n} \Ex_{Y_{<k} \sim \mu_\rho^{\cH}}\Bigl[\dKL\bigl(q_k(Y_{<k}) \,\big\|\, \rho\bigr)\Bigr],
\end{equation}
where $Y_{<k} := Y \cap V_{<k}$ and $q_k(Y_{<k}) := \Prb_{\mu_\rho^{\cH}}(v_k \in Y \mid Y \cap V_{<k} = Y_{<k})$. For any prefix $Y_{<k} \subseteq V_{<k}$ occurring with positive probability, downward closure forces $Y_{<k} \in \cI(\cH)$. An extension $Z \subseteq V_{\ge k}$ satisfies $Y_{<k} \sqcup Z \in \cI(\cH)$ if and only if no edge $E \in \cH$ with $E \cap V_{<k} \subseteq Y_{<k}$ satisfies $E \setminus Y_{<k} \subseteq Z$, because any edge intersecting $V_{<k} \setminus Y_{<k}$ is already avoided by $Y_{<k} \sqcup Z$. Hence $(Y \cap V_{\ge k} \mid Y \cap V_{<k} = Y_{<k})$ follows the hard-core law $\mu_\rho^{\cH'}$ on $V_{\ge k}$ for the filtered contraction
\[
  \cH' \;:=\; \Min\bigl\{E \setminus Y_{<k} : E \in \cH,\; E \cap V_{<k} \subseteq Y_{<k}\bigr\} \;\subseteq\; 2^{V_{\ge k}} \setminus \{\emptyset\}.
\]
Applying part~(1) to $(\cH', V_{\ge k})$ gives $q_k(Y_{<k}) = p_{\{v_k\}}^{\cH', \rho} \in [0, \rho]$.

Because $x \mapsto \dKL(x \,\|\, \rho)$ is continuous on $[0, \rho]$ and convex on $(0, \rho)$ with $\dKL(\rho \,\|\, \rho) = 0$ and $\dKL(0 \,\|\, \rho) = -\ln(1 - \rho)$, every $x \in [0, \rho]$ satisfies $\dKL(x \,\|\, \rho) \le (1 - x/\rho)(-\ln(1 - \rho))$. Substituting into~(eq:hc-kl) (noting $\Ex[q_k(Y_{<k})] = p_{\{v_k\}}^{\cH, \rho}$) and using~(eq:B-and-D) yields $M_\rho(\cH) \le -\ln(1 - \rho)\,B_\rho(\cH)$. Since $M_\rho(\cH) \ge 0$, we get $0 \le \tD(\cH, \rho) \le B_\rho(\cH)$, and differentiating via part~(2) gives
\[
  \frac{d}{d\rho}\left(\frac{M_\rho(\cH)}{-\ln(1 - \rho)}\right) \;=\; \frac{B_\rho(\cH)\bigl(-\ln(1 - \rho)\bigr) - M_\rho(\cH)}{(1 - \rho)\bigl(\ln(1 - \rho)\bigr)^2} \;\ge\; 0. \qedhere
\]

Next we prove a single-density bijection that converts $B_t(\cG)$ directly into a cover-weight bound whenever the rank $r_0$ is at most a fraction of $\rho / q$, avoiding integrals entirely via the 1D Lagrange Mean Value Theorem on $h_{\cG}(u)$.

**Lemma.** 
Let $\cG \subseteq 2^V \setminus \{\emptyset\}$ be an $r_0$-bounded hypergraph on a finite set $V$ ($r_0 \ge 1$), let $q > 0$, $K_{\mathrm{sr}} > 0$, and $\theta \in (0, 1)$, and let $\rho \in (0, 1)$ satisfy $\rho \ge K_{\mathrm{sr}}\,r_0\,q$. Then
\begin{equation}
  M_\rho(\cG) \;\ge\; (1 - \theta)\,e^{-\frac{r_0 - 1}{\theta K_{\mathrm{sr}} r_0}}\,\frac{-\ln(1 - \rho)}{q}\,\tau_q(\cG) \;\ge\; \frac{-\ln(1 - \rho)}{A_\theta(K_{\mathrm{sr}})\,q}\,\tau_q(\cG),
  \qquad
  A_\theta(K_{\mathrm{sr}}) := \frac{e^{1 / (\theta K_{\mathrm{sr}})}}{1 - \theta}.
\end{equation}
In particular:

- For $K_{\mathrm{sr}} = 3600$ and $\theta = 1/60$, $A_{1/60}(3600) = \frac{60}{59}\,e^{1/60} \le \bigl(\frac{60}{59}\bigr)^2 = \frac{3600}{3481} < 1.0342$.

- For $K_{\mathrm{sr}} = 30$ and $\theta = 1/5$, we have $A_{1/5}(30) = \frac{5}{4}\,e^{1/6} \le \frac{3}{2}$, so $\rho \ge 30\,r_0\,q$ yields $M_\rho(\cG) \ge \frac{2(-\ln(1 - \rho))}{3q}\,\tau_q(\cG)$.

- For $K_{\mathrm{sr}} = 2$, $\theta = 1/2$, and $q = \rho / (2 r_0)$, we have $M_\rho(\cG) \ge \tau_{\rho / (2 r_0)}(\cG)$ for every integer $r_0 \ge 1$.

**Proof.** 
If $\cG = \emptyset$, both sides vanish. Assume $\cG \neq \emptyset$ and fix any $t \in (0, 1)$. For each $Y \in \cI(\cG)$, every $E \in \cG$ satisfies $E \setminus Y \neq \emptyset$, so $\cK(Y) := \Min\{E \setminus Y : E \in \cG\} \subseteq 2^V \setminus \{\emptyset\}$ covers $\cG$; taking expectations yields $\tau_q(\cG) \le \Ex_{Y \sim \mu_t^{\cG}}[w_q(\cK(Y))]$.

We relate this expectation to $B_t(\cG)$ by grouping pairs $(Y, B)$ according to their union $Z = Y \sqcup B$. For each $Z \subseteq V$ with $Z \notin \cI(\cG)$, define $T_{\cG}(Z) := \bigcap\{E \in \cG : E \subseteq Z\}$ and $\tau(Z) := |T_{\cG}(Z)| \in \{0, 1, \dots, r_0\}$. We claim that $(Y, B) \mapsto (Y \sqcup B, B)$ is a bijection between
\[
  \Omega_1 := \bigl\{(Y, B) : Y \in \cI(\cG),\; B \in \cK(Y)\bigr\}
  \quad\text{and}\quad
  \Omega_2 := \bigl\{(Z, B) : Z \notin \cI(\cG),\; \emptyset \neq B \subseteq T_{\cG}(Z)\bigr\}.
\]
Indeed, given $(Y, B) \in \Omega_1$, we have $B = E_0 \setminus Y \neq \emptyset$ for some $E_0 \in \cG$, so $Z := Y \sqcup B \supseteq E_0$ lies outside $\cI(\cG)$. Every $E \in \cG$ inside $Z$ satisfies $\emptyset \neq E \setminus Y \subseteq B$, and minimality of $B \in \cK(Y)$ forces $E \setminus Y = B$, hence $B \subseteq E$; intersecting over all such $E$ gives $B \subseteq T_{\cG}(Z)$.

Conversely, given $(Z, B) \in \Omega_2$, put $Y := Z \setminus B$. No $E \in \cG$ lies in $Y$, else $E \subseteq Z$ would force $B \subseteq T_{\cG}(Z) \subseteq E \subseteq Z \setminus B$, contradicting $B \neq \emptyset$. Picking any $E_0 \in \cG$ inside $Z$ gives $B \subseteq E_0 \subseteq Y \sqcup B$, so $E_0 \setminus Y = B$, and any $E_1 \in \cG$ with $E_1 \setminus Y \subseteq B$ satisfies $E_1 \subseteq Z$ and therefore $B \subseteq E_1 \setminus Y$. Hence $B \in \cK(Y)$, establishing the bijection.

For singletons, $\{u\} \in \cK(Y)$ holds if and only if $u \in U_{\cG}(Y)$. Summing $\lambda_t^{|Y|}$ over $|B| = 1$ and $\lambda_t^{|Y|} q^{|B|}$ over all $(Y, B) \in \Omega_1$ through the bijection to $\Omega_2$ (noting that both sides vanish when $\tau(Z) = 0$) gives
\begin{align*}
  Z_{\cG}(\lambda_t)\,B_t(\cG) &\;=\; \sum_{Z \notin \cI(\cG)} \tau(Z)\,\lambda_t^{|Z| - 1}, \\
  Z_{\cG}(\lambda_t)\,\Ex_{\mu_t^{\cG}}\bigl[w_q(\cK(Y))\bigr] &\;=\; \sum_{Z \notin \cI(\cG)} \lambda_t^{|Z|}\Bigl[\bigl(1 + q / \lambda_t\bigr)^{\tau(Z)} - 1\Bigr].
\end{align*}
For $x := q / \lambda_t > 0$ and every integer $0 \le \tau \le r_0$, we have $(1 + x)^\tau - 1 = x\sum_{j=0}^{\tau-1}(1+x)^j \le \tau x e^{(r_0 - 1)x}$. Dividing by $Z_{\cG}(\lambda_t)$ yields the pointwise bound
\begin{equation}
  \tau_q(\cG) \;\le\; \Ex_{\mu_t^{\cG}}\bigl[w_q(\cK(Y))\bigr] \;\le\; e^{(r_0 - 1)q / \lambda_t}\,q\,B_t(\cG)
\end{equation}
for every $t \in (0, 1)$.

To select $t$ without assuming monotonicity of $B_t$, set $u_2 := -\ln(1 - \rho) > 0$ and $u_1 := \theta u_2 \in (0, u_2)$. By Lemma~(lem:hardcore)(2) and Lagrange's Mean Value Theorem applied to $h_{\cG}$ on $[u_1, u_2]$, there exists $u_* \in (u_1, u_2)$ such that $t_* := 1 - e^{-u_*} \in (1 - (1 - \rho)^\theta, \rho)$ satisfies (using $h_{\cG}(u_1) \ge 0$)
\[
  B_{t_*}(\cG) \;=\; h_{\cG}'(u_*) \;=\; \frac{h_{\cG}(u_2) - h_{\cG}(u_1)}{u_2 - u_1} \;\le\; \frac{M_\rho(\cG)}{(1 - \theta)\bigl(-\ln(1 - \rho)\bigr)}.
\]
Concavity of $\ln$ gives $(1 - \rho)^\theta \le 1 - \theta\rho$, so $\lambda_{t_*} > t_* > \theta\rho \ge \theta K_{\mathrm{sr}} r_0 q$ and hence $(r_0 - 1)q / \lambda_{t_*} \le \frac{r_0 - 1}{\theta K_{\mathrm{sr}} r_0} < \frac{1}{\theta K_{\mathrm{sr}}}$. Substituting $t = t_*$ into~(eq:small-edge-pointwise) establishes~(eq:small-edge-main). Parts~(1) and~(2) follow from $e^{1/60} \le \frac{60}{59}$ and $e^{1/6} \le \frac{6}{5}$; part~(3) follows from $-\ln(1 - \rho) > \rho$ together with $r_0 e^{-(1 - 1/r_0)} \ge 1$ for all integers $r_0 \ge 1$ (exact at $r_0 = 1$, $2 e^{-1/2} > 1$ since $e < 4$, and $r_0 e^{-(1 - 1/r_0)} > r_0 / e > 1$ for $r_0 \ge 3$).

Our backward induction in Section~(sec:backward) produces an active-survival residual $\sum e^{-k_a} q$. That residual cannot be absorbed into $q B_{\rho_0}(\cF)$ when $M_{\rho_0}(\cF)$ is tiny: for a single $k_i$-element edge $\cF = \{E\}$ as $\rho_0 \to 0$, we have $q B_{\rho_0}(\{E\}) \asymp k_i q \rho_0^{k_i - 1} \ll e^{-k_i} q$. The next lemma handles the small-probability regime $M_{\rho_0}(\cF) \le 1/50$ directly via a uniform-sprinkle Park--Pham argument.

**Lemma.** 
Let $\cF \subseteq 2^V \setminus \{\emptyset\}$ be an $r$-bounded hypergraph on a finite set $V$ of size $N \ge 2$ with $1 \le r \le N$, and let $q > 0$ and $\rho_0 \in (0, 2/3]$ satisfy $L := \rho_0 / q \ge 40{,}000\,(\ln N)^2 \ln(e r)$. Then
\begin{equation}
  \tau_q(\cF) \;\le\; 1.20\,\frac{q}{-\ln(1 - \rho_0)}\bigl(e^{M_{\rho_0}(\cF)} - 1\bigr).
\end{equation}

**Proof.** 
Assume $\cF \neq \emptyset$ (otherwise both sides vanish). Define $\ell_0 := r$, $\ell_i := \lfloor \ell_{i-1}/2 \rfloor$ for $i \ge 1$, and $m := \lfloor \log_2 r \rfloor + 1 \ge 1$, so that $\ell_{m-1} = 1$ and $\ell_m = 0$. Set $\rho_m := \frac{19}{20}\rho_0$, and when $m \ge 2$ set $\rho_1 = \dots = \rho_{m-1} := \frac{\rho_0}{20(m - 1)}$. Sample independent random subsets $W_i \sim \pi_{\rho_i}^V$ for $1 \le i \le m$, and write $W_{\le i} := \bigcup_{j=1}^i W_j$ (with $W_{\le 0} := \emptyset$). Since $W_{\le m} \sim \pi_{\tilde{\rho}}^V$ with $\tilde{\rho} = 1 - \prod_{i=1}^m (1 - \rho_i) \le \sum_{i=1}^m \rho_i \le \rho_0$, monotone coupling with $\pi_{\rho_0}^V$ gives $\Prb(W_{\le m} \in \cI(\cF)) \ge e^{-M_{\rho_0}(\cF)}$ and $\Prb(W_{\le i} \notin \cI(\cF)) \le 1 - e^{-M_{\rho_0}(\cF)}$ for every $1 \le i \le m$.

Fix a total order $\prec$ on $2^V$ and initialize $\cH_0 := \cF$. In round $i = 1, \dots, m$, given $\cH_{i-1}$ and $W_i$, for each $S' \in \cH_{i-1}$ choose the $\prec$-least $S'' \in \cH_{i-1}$ minimizing $|H \setminus W_i|$ over $\{H \in \cH_{i-1} : H \subseteq W_i \cup S'\}$ (nonempty because it contains $S'$), and put $T_i(S') := S'' \setminus W_i \subseteq S'$. Place every resulting $T_i(S')$ of size exceeding $\ell_i$ into $\cU_i$ and those of size at most $\ell_i$ into $\cH_i$.

We first check that $\bigcup_{i=1}^m \cU_i$ covers $\cF$ whenever $W_{\le m} \in \cI(\cF)$. By induction on $i \in \{0, \dots, m\}$, every $H \in \cH_i$ satisfies $|H| \le \ell_i$ and $H \cup W_{\le i}$ contains some edge $E \in \cF$ (in the inductive step, $H = S'' \setminus W_i$ gives $H \cup W_{\le i} \supseteq S'' \cup W_{\le i-1} \supseteq E$). On the event $\{W_{\le m} \in \cI(\cF)\}$, we cannot have $\emptyset \in \cH_m$, so $\ell_m = 0$ forces $\cH_m = \emptyset$. Following the nested chain $E \supseteq T_1(E) \supseteq T_2(T_1(E)) \supseteq \dots$ for each $E \in \cF$, every chain must exit into some $\cU_i$ with $|T| > \ell_i \ge 0$. Consequently $\bigcup_{i=1}^m \cU_i \subseteq 2^V \setminus \{\emptyset\}$ covers $\cF$, and
\begin{equation}
  \tau_q(\cF)\,e^{-M_{\rho_0}(\cF)} \;\le\; \tau_q(\cF)\,\Prb\bigl(W_{\le m} \in \cI(\cF)\bigr) \;\le\; \sum_{i=1}^{m} \Ex\bigl[w_q(\cU_i)\bigr].
\end{equation}

We next bound $\Ex[w_q(\cU_i)]$ by switching conditioned on $W_{\le i-1}$. Fix $i \in \{1, \dots, m\}$ and condition on $W_{\le i-1}$, which fixes $\cH_{i-1}$ independently of $W_i$. If $\cH_{i-1} = \emptyset$ or $W_i \notin \cI(\cH_{i-1})$ (so some $E_1 \in \cH_{i-1}$ lies in $W_i$ and achieves $|E_1 \setminus W_i| = 0 \le \ell_i$ for every $S'$), then $\cU_i = \emptyset$.

Otherwise, consider any pair $(W_i, T)$ with $T \in \cU_i(W_i)$ and $|T| = t \in \{\ell_i + 1, \dots, \ell_{i-1}\}$. Then $W_i \in \cI(\cH_{i-1})$ and $T = S'' \setminus W_i$ for a minimizer $S'' \in \cH_{i-1}$. Set $Z := W_i \sqcup T$, so $S'' \subseteq Z$ gives $Z \notin \cI(\cH_{i-1})$ and $W_{\le i-1} \cup Z \notin \cI(\cF)$. Let $S^*(Z) \in \cH_{i-1}$ be the $\prec$-first edge of $\cH_{i-1}$ inside $Z$. Because $S^*(Z) \subseteq Z \subseteq W_i \cup S'$, we have $S^*(Z) \setminus W_i \subseteq T$, while minimality of $|S'' \setminus W_i| = |T|$ forces equality $S^*(Z) \setminus W_i = T$.

Thus $T$ is one of at most $\binom{\ell_{i-1}}{t}$ subsets of $S^*(Z)$ of size $t$, and $W_i = Z \setminus T$ satisfies $\pi_{\rho_i}^V(W_i) = \bigl(\frac{1 - \rho_i}{\rho_i}\bigr)^t \pi_{\rho_i}^V(Z)$. Summing over $(W_i, T)$ and taking expectation over $W_{\le i-1}$ (where $W_{\le i-1} \cup Z$ has the law of $W_{\le i}$) gives
\begin{equation}
\begin{aligned}
  \Ex\bigl[w_q(\cU_i)\bigr] &\;\le\; S_i\,\Prb\bigl(W_{\le i} \notin \cI(\cF)\bigr) \;\le\; S_i\bigl(1 - e^{-M_{\rho_0}(\cF)}\bigr), \\
  S_i &\;:=\; \sum_{t = \ell_i + 1}^{\ell_{i-1}} \binom{\ell_{i-1}}{t}\left(\frac{q(1 - \rho_i)}{\rho_i}\right)^t.
\end{aligned}
\end{equation}

Combining~(eq:pp-cover-exp) and~(eq:pp-switch) and dividing by $e^{-M_{\rho_0}(\cF)}$ yields $\tau_q(\cF) \le \bigl(\sum_{i=1}^m S_i\bigr)(e^{M_{\rho_0}(\cF)} - 1)$, and it remains to bound $(-\ln(1 - \rho_0))\sum_{i=1}^m S_i$. Since $-\ln(1 - u) = \ln(1 + \frac{u}{1-u}) \le \frac{u}{1 - u}$ for $u \in (0, 1)$, we have $\frac{1 - \rho_0}{\rho_0}(-\ln(1 - \rho_0)) \le 1$, and $u \mapsto \frac{-\ln(1-u)}{u}$ is nondecreasing on $(0, 1)$, so $\frac{-\ln(1-\rho_0)}{\rho_0} \le \frac{3}{2}\ln 3$ for $\rho_0 \in (0, 2/3]$. In the final round $i = m$, $\ell_{m-1} = 1$, $\ell_m = 0$, and $\rho_m = \frac{19}{20}\rho_0$ give
\[
  S_m\bigl(-\ln(1 - \rho_0)\bigr) \;=\; \frac{(1 - \rho_0) + \frac{1}{20}\rho_0}{\frac{19}{20}\rho_0}\bigl(-\ln(1 - \rho_0)\bigr)\,q \;\le\; \frac{20 + \ln 3}{19}\,q \;<\; 1.1105\,q.
\]
When $m \ge 2$ (so $N \ge r \ge 2$), put $x := \frac{q}{\rho_i} = \frac{20(m - 1)}{L}$. Since $m - 1 = \lfloor \log_2 r \rfloor \le \frac{\ln N}{\ln 2}$ and $\ln(er) \ge \ln(2e)$, we have $x \le \frac{20}{40{,}000(\ln 2)^2\ln(2e)} < 0.000615 < \frac{1}{100}$. For $i = m - 1$, $\ell_{m-1} = 1$ forces $\ell_{m-2} \in \{2, 3\}$ and $S_{m-1} \le 3x^2 + x^3$. For $1 \le i \le m - 2$, the integers $\ell_1 > \dots > \ell_{m-2} \ge 2$ are distinct with $\ell_{i-1} \le 2\ell_i + 1$, giving $S_i \le x^{\ell_i+1}2^{\ell_{i-1}} \le 2x(4x)^{\ell_i}$ and $\sum_{i=1}^{m-2} S_i \le \frac{32x^3}{1 - 4x} < 64x^3$. Hence $\sum_{i=1}^{m-1} S_i \le 3x^2 + 65x^3 < 4x^2 = \frac{1600(m-1)^2}{L}\frac{q}{\rho_0}$, and
\[
  \left(\sum_{i=1}^{m-1} S_i\right)\bigl(-\ln(1 - \rho_0)\bigr) \;\le\; \frac{3\ln 3}{50\,(\ln 2)^2 \ln(2e)}\,q \;<\; 0.0811\,q.
\]
Summing both contributions gives $\bigl(\sum_{i=1}^m S_i\bigr)(-\ln(1 - \rho_0)) < (1.1105 + 0.0811)q < 1.20\,q$, which proves~(eq:pp-main).

The last primitive of this section controls how the hard-core measure and its normalized slack $\tD(\cH, \rho)$ evolve when we independently thin a hard-core sample $Y \sim \mu_\rho^{\cH}$ at rate $\gamma$. Crucially, the slack drift scales linearly with $\gamma$ rather than blowing up with any floor parameter $\delta$.

**Lemma.** 
Let $\cH \subseteq 2^V \setminus \{\emptyset\}$ be an antichain on a finite set $V$, let $\rho, \gamma \in (0, 1)$, and set $\rho' := \frac{(1 - \gamma)\rho}{1 - \gamma\rho} \in (0, \rho)$. Couple $Y \sim \mu_\rho^{\cH}$ with $A_{\mathrm{draw}} := Y \cap \xi$ for an independent $\xi \sim \pi_\gamma^V$, and write $\nu_\gamma$ for the marginal law of $A_{\mathrm{draw}}$ on $\cI(\cH)$. For each $A \in \cI(\cH)$, set $S_{\cH}(A) := U_{\cH}(A)$, $V_A := V \setminus (A \sqcup S_{\cH}(A))$, and $\cH_A := \{F \in \Min\{E \setminus A : E \in \cH\} : |F| \ge 2\}$. Then:

- Every $F \in \cH_A$ satisfies $F \subseteq V_A$ (so $\cH_A$ is an antichain on $V_A$ with $\emptyset \notin \cH_A$). Conditioned on $A_{\mathrm{draw}} = A$, the remainder $R := Y \setminus A$ has law $\mu_{\rho'}^{\cH_A}$ on $V_A$, we have $U_{\cH}(Y) = S_{\cH}(A) \sqcup U_{\cH_A}(R)$ pathwise, and $B_\rho(\cH) = \Ex_{A \sim \nu_\gamma}\bigl[|S_{\cH}(A)| + B_{\rho'}(\cH_A)\bigr]$.

- $\Ex_{A \sim \nu_\gamma}\bigl[\tD(\cH_A, \rho')\bigr] \;\le\; \tD(\cH, \rho) + \frac{\gamma}{1 - \gamma}\,B_\rho(\cH)$.

**Proof.** 
For~(1), fix $A \in \cI(\cH)$. Because no edge of $\cH$ lies in $A$, we have $\emptyset \notin \Min\{E \setminus A : E \in \cH\}$. The singleton elements of $\Min\{E \setminus A : E \in \cH\}$ are precisely $\{\{u\} : u \in S_{\cH}(A)\}$, so every minimal element $F$ with $|F| \ge 2$ is disjoint from $S_{\cH}(A)$ and hence lies in $V_A$. For any $R \subseteq V \setminus A$, the union $A \sqcup R$ belongs to $\cI(\cH)$ if and only if $R \subseteq V_A$ and $R \in \cI(\cH_A)$, in which case
\begin{equation}
  \Prb(Y = A \sqcup R,\; A_{\mathrm{draw}} = A) \;=\; Z_{\cH}(\lambda_\rho)^{-1}\,(\gamma\lambda_\rho)^{|A|}\bigl((1 - \gamma)\lambda_\rho\bigr)^{|R|}.
\end{equation}
Since $(1 - \gamma)\lambda_\rho = \frac{(1 - \gamma)\rho}{1 - \rho} = \frac{\rho'}{1 - \rho'} = \lambda_{\rho'}$ and $1 - \rho = (1 - \gamma\rho)(1 - \rho')$, conditioning on $A_{\mathrm{draw}} = A$ leaves $R \sim \mu_{\rho'}^{\cH_A}$ on $V_A$. Moreover, for $Y = A \sqcup R$ with $R \in \cI(\cH_A)$, the complement $V \setminus Y$ splits as $S_{\cH}(A) \sqcup (V_A \setminus R)$: every $u \in S_{\cH}(A)$ satisfies $A \cup \{u\} \notin \cI(\cH)$ and hence $Y \cup \{u\} \notin \cI(\cH)$, while for $u \in V_A \setminus R$ we have $Y \cup \{u\} \notin \cI(\cH)$ if and only if $u \in U_{\cH_A}(R)$. Thus $U_{\cH}(Y) = S_{\cH}(A) \sqcup U_{\cH_A}(R)$ pathwise, and taking expectations yields $B_\rho(\cH) = \Ex_{\nu_\gamma}[|S_{\cH}(A)| + B_{\rho'}(\cH_A)]$.

For~(2), sum~(eq:thin-joint) over $R \in \cI(\cH_A)$. Using $Z_{\cH}(\lambda_\rho)^{-1} = (1 - \rho)^{|V|} e^{M_\rho(\cH)}$, $Z_{\cH_A}(\lambda_{\rho'}) = (1 - \rho')^{-|V_A|} e^{-M_{\rho'}(\cH_A)}$ (with $|V_A| = |V| - |A| - |S_{\cH}(A)|$), and $\frac{1 - \rho}{1 - \rho'} = 1 - \gamma\rho$ gives
\[
  \nu_\gamma(A) \;=\; (\gamma\rho)^{|A|}(1 - \gamma\rho)^{|V| - |A|}\,\exp\Bigl(M_\rho(\cH) - M_{\rho'}(\cH_A) + \ln(1 - \rho')\,|S_{\cH}(A)|\Bigr).
\]
Taking $\Ex_{A \sim \nu_\gamma}[\ln(\nu_\gamma(A)/\pi_{\gamma\rho}^V(A))]$ yields the exact identity
\begin{equation}
  M_\rho(\cH) \;=\; \DKL\bigl(\nu_\gamma \,\big\|\, \pi_{\gamma\rho}^V\bigr) + \Ex_{\nu_\gamma}\bigl[M_{\rho'}(\cH_A)\bigr] - \ln(1 - \rho')\,\Ex_{\nu_\gamma}\bigl[|S_{\cH}(A)|\bigr].
\end{equation}
Enumerate $V = \{v_1, \dots, v_n\}$. Under $(Y, \xi) \sim \mu_\rho^{\cH} \otimes \pi_\gamma^V$ with $A_{\mathrm{draw}} = Y \cap \xi$, the indicator $\ind_{v_k \in \xi} \sim \mathrm{Ber}(\gamma)$ is independent of $(Y, \xi_{<k})$ and $\xi_{<k}$ is independent of $Y$, so $\Prb(v_k \in A_{\mathrm{draw}} \mid Y_{<k}, A_{<k}) = \gamma\Prb_{\mu_\rho^{\cH}}(v_k \in Y \mid Y_{<k}) \in [0, \gamma\rho]$ by the prefix conditioning in Lemma~(lem:hardcore)(3). Averaging over $Y_{<k}$ given $A_{<k}$ preserves $\Prb_{\nu_\gamma}(v_k \in A_{\mathrm{draw}} \mid A_{<k}) \in [0, \gamma\rho]$ pointwise with expectation $\gamma p_{\{v_k\}}^{\cH, \rho}$. Applying the KL chain rule and convexity of $x \mapsto \dKL(x \,\|\, \gamma\rho)$ on $[0, \gamma\rho]$ gives
\begin{equation}
  \DKL\bigl(\nu_\gamma \,\big\|\, \pi_{\gamma\rho}^V\bigr) \;\le\; \sum_{k=1}^n \left(1 - \frac{\gamma p_{\{v_k\}}^{\cH, \rho}}{\gamma\rho}\right)\bigl(-\ln(1 - \gamma\rho)\bigr) \;=\; -\ln(1 - \gamma\rho)\,B_\rho(\cH).
\end{equation}
Because $0 < \rho' < \rho < 1$ implies $0 < -\ln(1 - \rho') < -\ln(1 - \rho)$ and $M_\rho(\cH) \ge 0$, we have $\frac{M_\rho(\cH)}{-\ln(1 - \rho')} \ge \frac{M_\rho(\cH)}{-\ln(1 - \rho)}$. Dividing~(eq:thin-kl-id) by $-\ln(1 - \rho')$, applying~(eq:thin-kl-bound), and subtracting from $B_\rho(\cH) - \Ex_{\nu_\gamma}[|S_{\cH}(A)|] = \Ex_{\nu_\gamma}[B_{\rho'}(\cH_A)]$ produces
\[
  \Ex_{\nu_\gamma}\bigl[\tD(\cH_A, \rho')\bigr] \;\le\; \tD(\cH, \rho) + \frac{-\ln(1 - \gamma\rho)}{-\ln(1 - \rho')}\,B_\rho(\cH).
\]
Finally, $-\ln(1 - \gamma\rho) \le \frac{\gamma\rho}{1 - \gamma\rho}$ and $-\ln(1 - \rho') \ge \rho' = \frac{(1 - \gamma)\rho}{1 - \gamma\rho}$ yield $\frac{-\ln(1 - \gamma\rho)}{-\ln(1 - \rho')} \le \frac{\gamma}{1 - \gamma}$.

## Non-Minimal Cliff Switching, Uniform \texorpdfstring{$c$
{c}-Badness, and the \texorpdfstring{$2$}{2}-Rule Outer Tree}

To shrink edge sizes from $k_i$ to $k_{i+1}$ without losing track of large fragments, we must classify edges $F \in \cH_A$ in the top window $k_{i+1} < |F| \le k_i$ after a $\gamma$-thinning draw $A \sim \nu_\gamma$. A naive switching step that covers only edges $F$ having a high-marginal codimension-$1$ subset $F \setminus \{u\}$ ($c$-routable edges) leaves behind edges $F$ whose codimension-$1$ subsets are all $c$-bad, yet which may still contain smaller subsets $J \subsetneq F$ ($|J| \ge k_{i+1}$) that are *not* $c$-bad. To force every surviving top-window edge to be uniformly $c$-bad across all proper subsets of size at least $k_{i+1}$ (Lemma~(lem:uniform-bad)), we also pay off every *non-minimal $c$-cliff* $I \subsetneq F$ where the marginal drops below $(c\rho')^{|I|}$ for the first time along an increasing chain. Because every vertex deleted at a cliff is blocked with conditional probability exceeding $1 - c$, both $c$-routable edges and $c$-cliffs are charged to $B_\rho(\cH)$ through a single global injection $(A, I) \mapsto (Z_I, T_{\mathrm{diff}})$.

We also decouple the target antichain $\cG_{\mathrm{rem}}$ (of rank at most $k_i$, whose cover weight we track) from the ambient antichain $\cH \supseteq \cG_{\mathrm{rem}}$ (which governs the hard-core measure $\mu_\rho^{\cH}$ and potential $\tPsi_t(\cH)$). Decoupling lets the backward induction discard or park edges from $\cG_{\mathrm{rem}}$ without distorting $\mu_\rho^{\cH}$; routing through $\cG_{\mathrm{rem}, A}^*$ anchors each canonical parent $E' \in \cG_{\mathrm{rem}}$ so that $|T_{\mathrm{diff}}| \le k_i - |I|$, while passing to minimal edges $F \in \cK_A^* \subseteq \cH_A$ ensures that every proper subset of $F$ is independent in $\cH_A$.

Fix a finite set $V$ endowed with a total order $<$, antichains $\cG_{\mathrm{rem}} \subseteq \cH \subseteq 2^V \setminus \{\emptyset\}$ with $\rank(\cG_{\mathrm{rem}}) \le k_i$, integers $1 \le k_{i+1} < k_i$, parameters $\rho, \gamma, c \in (0, 1)$, $\rho' := \frac{(1 - \gamma)\rho}{1 - \gamma\rho}$, and $q = \rho / L > 0$. Under Lemma~(lem:thinning)'s notation, for each $A \in \cI(\cH)$ define
\begin{align*}
  \cG_{\mathrm{rem}, A}^* &\;:=\; \Min\bigl\{E \setminus A : E \in \cG_{\mathrm{rem}},\; (E \setminus A) \cap S_{\cH}(A) = \emptyset\bigr\}, \\
  \cK_A^* &\;:=\; \bigl\{F \in \cH_A : F \subseteq G \text{ for some } G \in \cG_{\mathrm{rem}, A}^*\bigr\}, \\
  \cF_{\mathrm{top}}(A) &\;:=\; \bigl\{F \in \cK_A^* : |F| > k_{i+1}\bigr\}, \\
  \cF_{\mathrm{top}, \crout}(A) &\;:=\; \bigl\{F \in \cF_{\mathrm{top}}(A) : p_{F \setminus \{u\}}^{\cH_A, \rho'} \ge (c\rho')^{|F| - 1} \text{ for some } u \in F\bigr\},
\end{align*}
and the *non-minimal top-window $c$-cliff family*
\begin{multline}
  \cC_{\mathrm{cliff}}^{\mathrm{top}}(A) \;:=\; \Bigl\{I \in \cI(\cH_A) : |I| > k_{i+1},\; I \subseteq F \text{ for some } F \in \cF_{\mathrm{top}}(A),\\
  p_I^{\cH_A, \rho'} < (c\rho')^{|I|},\; p_{I \setminus \{v\}}^{\cH_A, \rho'} \ge (c\rho')^{|I| - 1} \text{ for some } v \in I\Bigr\}.
\end{multline}
Every $I \in \cC_{\mathrm{cliff}}^{\mathrm{top}}(A)$ lies in $\cI(\cH_A)$ while $F \in \cH_A$, so $I \subsetneq F$ strictly and $k_{i+1} + 1 \le |I| \le k_i - 1$.

**Lemma.** 
For each integer $m$, write $\cF_{\mathrm{top}, \crout}^{(m)}(A)$ and $\cC_{\mathrm{cliff}}^{\mathrm{top}, (m)}(A)$ for the $m$-element sets in $\cF_{\mathrm{top}, \crout}(A)$ and $\cC_{\mathrm{cliff}}^{\mathrm{top}}(A)$, respectively.

- For every integer $0 \le j \le k_i - k_{i+1} - 1$,
\begin{equation}
  \Ex_{A \sim \nu_\gamma}\Bigl[w_q\bigl(\cF_{\mathrm{top}, \crout}^{(k_i - j)}(A)\bigr)\Bigr] \;\le\; \binom{|V|}{\le j}\left(\frac{1 - \gamma\rho}{c\gamma L}\right)^{k_i - j - 1} q\,\Ex_{\nu_\gamma}\bigl[|S_{\cH}(A)|\bigr].
\end{equation}

- For every integer $1 \le j \le k_i - k_{i+1} - 1$,
\begin{equation}
  \Ex_{A \sim \nu_\gamma}\Bigl[w_q\bigl(\cC_{\mathrm{cliff}}^{\mathrm{top}, (k_i - j)}(A)\bigr)\Bigr] \;\le\; \frac{1}{1 - c}\binom{|V|}{\le j}\left(\frac{1 - \gamma\rho}{c\gamma L}\right)^{k_i - j - 1} q\,B_\rho(\cH).
\end{equation}

**Proof.** 
We first establish a global injectivity property for arbitrary subsets $I$ of top-window edges. Fix $m := k_i - j$, and consider all pairs $(A, I)$ with $A \in \cI(\cH)$, $|I| = m$, and $I \subseteq F$ for some $F \in \cF_{\mathrm{top}}(A)$. Order $2^V$ lexicographically by size and then by $<$-sorted tuple. To each such pair $(A, I)$, canonically assign the lexicographically first $F \in \cF_{\mathrm{top}}(A)$ containing $I$, the first $G \in \cG_{\mathrm{rem}, A}^*$ containing $F$, and the first $E' \in \cG_{\mathrm{rem}}$ with $E' \setminus A = G$. Since $I \subseteq F \subseteq G = E' \setminus A$, the sets $A$ and $I$ are disjoint and $I \subseteq E'$, so $Z_I := A \sqcup I$ and $T_{\mathrm{diff}} := E' \setminus I$ satisfy $E' = I \sqcup T_{\mathrm{diff}}$ and $|T_{\mathrm{diff}}| = |E'| - m \le k_i - m = j$.

We claim that $(A, I) \mapsto (Z_I, T_{\mathrm{diff}})$ is globally injective. Suppose $(A_1, I_1)$ and $(A_2, I_2)$, with canonical parents $E'_1, E'_2 \in \cG_{\mathrm{rem}}$, share $A_1 \sqcup I_1 = A_2 \sqcup I_2 = Z_I$ and $E'_1 \setminus I_1 = E'_2 \setminus I_2 = T_{\mathrm{diff}}$. Then $I_2 \setminus A_1 \subseteq (A_2 \sqcup I_2) \setminus A_1 = I_1$, and because $I_1 \cap A_1 = \emptyset$,
\[
  E'_2 \setminus A_1 \;=\; (I_2 \setminus A_1) \cup (T_{\mathrm{diff}} \setminus A_1) \;\subseteq\; I_1 \cup (T_{\mathrm{diff}} \setminus A_1) \;=\; (I_1 \sqcup T_{\mathrm{diff}}) \setminus A_1 \;=\; E'_1 \setminus A_1.
\]
Since $E'_1 \setminus A_1 \in \cG_{\mathrm{rem}, A_1}^*$ is disjoint from $S_{\cH}(A_1)$, its subset $E'_2 \setminus A_1$ is also disjoint from $S_{\cH}(A_1)$, so minimality of $E'_1 \setminus A_1$ in $\cG_{\mathrm{rem}, A_1}^*$ forces $E'_2 \setminus A_1 = E'_1 \setminus A_1$. Consequently $I_1 \subseteq E'_1 \setminus A_1 = (I_2 \setminus A_1) \cup (T_{\mathrm{diff}} \setminus A_1)$; as $I_1 \cap T_{\mathrm{diff}} = \emptyset$, this implies $I_1 \subseteq I_2$. By symmetry $I_2 \subseteq I_1$, so $I_1 = I_2$ and $A_1 = Z_I \setminus I_1 = A_2$.

To prove~(1), for each $F \in \cF_{\mathrm{top}, \crout}^{(m)}(A)$, let $u \in F$ be the $<$-least vertex with $p_J^{\cH_A, \rho'} \ge (c\rho')^{m - 1}$ for $J := F \setminus \{u\}$. Because $F \in \cH_A \subseteq 2^{V_A}$ is minimal in $\cH_A$, we have $J \in \cI(\cH_A)$ and $J \subseteq V_A$, so $A^* := A \sqcup J \in \cI(\cH)$, $u \notin A^*$, and $A^* \sqcup \{u\} = A \sqcup F \notin \cI(\cH)$, meaning $u \in S_{\cH}(A^*)$. Moreover, $R'' \mapsto J \sqcup R''$ bijects $\{R'' \subseteq V \setminus A^* : A^* \sqcup R'' \in \cI(\cH)\}$ onto $\{R \in \cI(\cH_A) : J \subseteq R\}$ while adding $m - 1$ to cardinality. Summing the joint weights of Lemma~(lem:thinning)(1) gives
\[
  \nu_\gamma(A^*) \;=\; \nu_\gamma(A)\left(\frac{\gamma\lambda_\rho}{\lambda_{\rho'}}\right)^{m - 1} p_J^{\cH_A, \rho'} \;=\; \nu_\gamma(A)\left(\frac{\gamma}{1 - \gamma}\right)^{m - 1} p_J^{\cH_A, \rho'}.
\]
Using $p_J^{\cH_A, \rho'} \ge (c\rho')^{m - 1}$ and $\frac{1 - \gamma}{\gamma\rho'} = \frac{1 - \gamma\rho}{\gamma\rho}$, we obtain $\nu_\gamma(A)\,q^m \le \bigl(\frac{1 - \gamma\rho}{c\gamma L}\bigr)^{m - 1} q\,\nu_\gamma(A^*)$. Because $Z_F = A^* \sqcup \{u\}$, the map $(A, F) \mapsto (A^*, u, T_{\mathrm{diff}})$ is globally injective, and summing over $|T_{\mathrm{diff}}| \le j$, $A^* \in \cI(\cH)$, and $u \in S_{\cH}(A^*)$ yields~(1).

To prove~(2), for each $I \in \cC_{\mathrm{cliff}}^{\mathrm{top}, (m)}(A)$, let $v \in I$ be the $<$-least vertex with $p_J^{\cH_A, \rho'} \ge (c\rho')^{m - 1}$ for $J := I \setminus \{v\}$, and set $A^* := A \sqcup J \in \cI(\cH)$. Conditioning $R \sim \mu_{\rho'}^{\cH_A}$ on $\{J \subseteq R\}$ produces the hard-core measure at density $\rho'$ on $V_A \setminus J$ for $\cH' := \Min\{F' \setminus J : F' \in \cH_A\} \subseteq 2^{V_A \setminus J} \setminus \{\emptyset\}$, with marginal at $v \in V_A \setminus J$ equal to $p_I^{\cH_A, \rho'} / p_J^{\cH_A, \rho'}$. By Lemma~(lem:hardcore)(1) applied to $\cH'$ at $v$,
\[
  \Prb_{R \sim \mu_{\rho'}^{\cH_A}}\bigl(v \in U_{\cH_A}(R) \mid J \subseteq R\bigr) \;=\; 1 - \frac{p_I^{\cH_A, \rho'}}{\rho'\,p_J^{\cH_A, \rho'}} \;>\; 1 - \frac{(c\rho')^m}{\rho'(c\rho')^{m - 1}} \;=\; 1 - c.
\]
Under the coupling $(Y, A_{\mathrm{draw}})$ of Lemma~(lem:thinning), every $Y = A \sqcup R$ with $R \supseteq J$ satisfies $v \in U_{\cH_A}(R)$ if and only if $v \in U_{\cH}(Y)$ (as $v \in V_A$), and for every $Y^* \in \cI(\cH)$ containing $A^*$ we have $\Prb(Y = Y^*, A_{\mathrm{draw}} = A) = \bigl(\frac{1 - \gamma}{\gamma}\bigr)^{m - 1}\Prb(Y = Y^*, A_{\mathrm{draw}} = A^*)$. Substituting $\frac{1 - \gamma}{\gamma\rho'} = \frac{1 - \gamma\rho}{\gamma\rho}$ and $q^m = q(\rho / L)^{m - 1}$ yields
\[
  \nu_\gamma(A)\,q^m \;<\; \frac{1}{1 - c}\left(\frac{1 - \gamma\rho}{c\gamma L}\right)^{m - 1} q \sum_{\substack{Y^* \in \cI(\cH) \\ A^* \subseteq Y^*,\, v \in U_{\cH}(Y^*)}} \Prb\bigl(Y = Y^*,\; A_{\mathrm{draw}} = A^*\bigr).
\]
Since $Z_I = A^* \sqcup \{v\}$, the map $(A, I) \mapsto (A^*, v, T_{\mathrm{diff}})$ is globally injective, and summing over $|T_{\mathrm{diff}}| \le j$, $Y^* \in \cI(\cH)$, $v \in U_{\cH}(Y^*)$, and $A^* \subseteq Y^*$ gives~(2).

**Lemma.** 
Define
\begin{equation}
  \cF_{\mathrm{surv}}^*(A) \;:=\; \bigl\{F \in \cF_{\mathrm{top}}(A) \setminus \cF_{\mathrm{top}, \crout}(A) : \text{no } I \in \cC_{\mathrm{cliff}}^{\mathrm{top}}(A) \text{ satisfies } I \subseteq F\bigr\}.
\end{equation}
For every $A \in \cI(\cH)$, every $F \in \cF_{\mathrm{surv}}^*(A)$, and every proper subset $J \subsetneq F$ with $|J| \ge k_{i+1}$, we have $J \in \cI(\cH_A)$ and $p_J^{\cH_A, \rho'} < (c\rho')^{|J|}$.

**Proof.** 
Because $F \in \cH_A$ and $\cH_A$ is an antichain, every proper subset $J \subsetneq F$ lies in $\cI(\cH_A)$. Suppose for contradiction that $p_J^{\cH_A, \rho'} \ge (c\rho')^{|J|}$, and choose $u \in F \setminus J$. Since $F \notin \cF_{\mathrm{top}, \crout}(A)$, we have $p_{F \setminus \{u\}}^{\cH_A, \rho'} < (c\rho')^{|F| - 1}$, forcing $J \subsetneq F \setminus \{u\}$ strictly.

Enumerate $(F \setminus \{u\}) \setminus J = \{v_1, \dots, v_d\}$ ($d \ge 1$), put $K_t := J \sqcup \{v_1, \dots, v_t\}$ for $0 \le t \le d$, and let $t^* \in \{1, \dots, d\}$ be the least index with $p_{K_{t^*}}^{\cH_A, \rho'} < (c\rho')^{|K_{t^*}|}$. Then $I^* := K_{t^*} \subsetneq F$ lies in $\cI(\cH_A)$, satisfies $|I^*| = |J| + t^* > k_{i+1}$, and obeys $p_{I^* \setminus \{v_{t^*}\}}^{\cH_A, \rho'} \ge (c\rho')^{|I^*| - 1}$, placing $I^* \in \cC_{\mathrm{cliff}}^{\mathrm{top}}(A)$ by~(eq:cliff-def) and contradicting~(eq:surv-def).

We now partition $\cI(\cH_0)$ into $\beta$-spread leaves via a two-rule decision tree. Stripping singletons pays exact unit gain in the potential $\Psi(\cH) = \alpha B_{\rho'}(\cH) + \lambda_D \tD(\cH, \rho')$, while branching on any $\beta$-bad independent set $I$ increases $B_{\rho'}$ in expectation by $\Delta B > 0$ but decreases $\tD$ by more than $(\ln(1/\beta) - 1)\,\Delta B$, yielding $\Delta \Psi \le 0$ at zero cover cost whenever $\beta < 1/e$ and $\lambda_D \ge \alpha / (\ln(1/\beta) - 1)$. Because every leaf is globally $\beta$-spread, any $c$-bad set $J$ survives to leaves of total probability strictly below $(c/\beta)^{|J|}$.

**Theorem ($2$-rule outer tree).** 
Let $\cH_0 \subseteq 2^{V_0'} \setminus \{\emptyset\}$ be an antichain on a finite set $V_0'$, and fix $\rho' \in (0, 1)$ and $0 < c < \beta < 1/e$. Construct a finite rooted decision tree $\cT$ starting at $(V_0', \cH_0, C = \emptyset, D = \emptyset)$ by repeatedly applying at each state $(V, \cH, C, D)$ the first applicable rule until neither applies:

- \textup{(Singleton stripping.)} If $S := \{v \in V : \{v\} \in \cH\} \neq \emptyset$, move with probability $1$ to $(V \setminus S,\, \cH - S,\, C,\, D \sqcup S)$, where $\cH - S := \{E \in \cH : E \cap S = \emptyset\}$.

- \textup{($\beta$-bad set branching.)} Otherwise, if some $I \in \cI(\cH) \setminus \{\emptyset\}$ satisfies $p_I := p_I^{\cH, \rho'} < (\beta\rho')^{|I|}$, pick one such $I$ and branch with probability $p_I$ to $(V \setminus I,\, \Min\{E \setminus I : E \in \cH\},\, C \sqcup I,\, D)$ and with probability $1 - p_I$ to $(V,\, \Min(\cH \cup \{I\}),\, C,\, D)$.

Let $\cL$ denote the set of leaves of $\cT$, with leaf distribution $\pi$ ($\pi_\ell > 0$, $\sum_{\ell \in \cL} \pi_\ell = 1$) and states $(V_\ell, \cH_\ell, C_\ell, D_\ell)$. Then:

- \textup{(Unit-gain drift.)} For every $d > 0$, every $\alpha \in [1, 1 + d]$, and $\lambda_D := \frac{1 + d}{\ln(1/\beta) - 1} > 0$, the potential $\Psi(\cH) := \alpha B_{\rho'}(\cH) + \lambda_D \tD(\cH, \rho')$ satisfies, for all $q > 0$,
\begin{equation}
  \Ex_{\ell \sim \pi}\bigl[q\,|D_\ell|\bigr] \;\le\; q\Bigl(\Psi(\cH_0) - \Ex_{\ell \sim \pi}\bigl[\Psi(\cH_\ell)\bigr]\Bigr).
\end{equation}

- \textup{(Survival contraction.)} For every $J \in \cI(\cH_0) \setminus \{\emptyset\}$ with $p_J^{\cH_0, \rho'} < (c\rho')^{|J|}$, the set of leaves $\cL_{\mathrm{alive}}(J) := \{\ell \in \cL : J \cap D_\ell = \emptyset \text{ and } J \setminus C_\ell \in \cI(\cH_\ell)\}$ satisfies
\begin{equation}
  \sum_{\ell \in \cL_{\mathrm{alive}}(J)} \pi_\ell \;<\; \left(\frac{c}{\beta}\right)^{|J|}.
\end{equation}

- \textup{(Per-edge survival decay.)} When $\cH_0 = \cH_A$ on $V_0' = V_A$ and $F \in \cF_{\mathrm{surv}}^*(A)$ ($k_{i+1} < |F| \le k_i$), the leaves $\ell \in \cL$ satisfying $F \cap D_\ell = \emptyset$ and $\min\{|F'| : F' \in \cH_\ell,\; F' \subseteq F \setminus C_\ell\} > k_{i+1}$ have total probability strictly less than $\binom{k_i}{\le k_i - k_{i+1}}\bigl(\frac{c}{\beta}\bigr)^{k_{i+1}}$.

**Proof.** 
We first verify well-definedness, termination, and leaf $\beta$-spreadness. At any state $(V, \cH, C, D)$ where $\cH \subseteq 2^V \setminus \{\emptyset\}$ is an antichain and $V_0' = V \sqcup C \sqcup D$, if Rule~(1) fires then every non-singleton edge of $\cH$ is disjoint from $S$, so $\cH - S \subseteq 2^{V \setminus S} \setminus \{\emptyset\}$ is an antichain with $\cI_{V \setminus S}(\cH - S) = \cI_V(\cH)$. If Rule~(2) fires on $I \in \cI(\cH) \setminus \{\emptyset\}$, no $E \in \cH$ lies in $I$, so $\emptyset \notin \Min\{E \setminus I : E \in \cH\} \subseteq 2^{V \setminus I} \setminus \{\emptyset\}$; moreover $0 < \mu_{\rho'}^{\cH}(I) \le p_I < (\beta\rho')^{|I|} < 1$, and $\cI(\Min(\cH \cup \{I\})) = \cI(\cH) \setminus \{R \in \cI(\cH) : I \subseteq R\}$ is strictly smaller than $\cI(\cH)$.

Each transition strictly decreases $(|V|, |\cI(\cH)|) \in \mathbb{N}^2$ lexicographically, so $\cT$ terminates finitely. By induction down $\cT$, the leaf events $E_\ell := \{C_\ell \sqcup R'' : R'' \in \cI(\cH_\ell)\}$ partition $\cI(\cH_0)$ with $\pi_\ell = \mu_{\rho'}^{\cH_0}(E_\ell)$ and conditional law $(R \setminus C_\ell \mid R \in E_\ell) \sim \mu_{\rho'}^{\cH_\ell}$ on $V_\ell$; termination of Rule~(2) guarantees $p_{I'}^{\cH_\ell, \rho'} \ge (\beta\rho')^{|I'|}$ for every $I' \in \cI(\cH_\ell)$.

To prove~(a), evaluate the expected one-step changes $\Delta B$, $\Delta M$, $\Delta \tD = \Delta B - \frac{\Delta M}{-\ln(1 - \rho')}$, and $\Delta \Psi = \alpha\Delta B + \lambda_D \Delta \tD$ at each internal node $(V, \cH, C, D)$. Under Rule~(1), $Z_{\cH - S}(\lambda_{\rho'}) = Z_{\cH}(\lambda_{\rho'})$ and $|V \setminus S| = |V| - |S|$ give $\Delta B = -|S|$, $\Delta M = \ln(1 - \rho')\,|S|$, and $\Delta \tD = 0$, so the step cover cost obeys $q|S| \le \alpha q|S| = q(-\Delta \Psi)$ because $\alpha \ge 1$. Under Rule~(2), write $\cH_1 := \Min\{E \setminus I : E \in \cH\}$ on $V \setminus I$ and $\cH_2 := \Min(\cH \cup \{I\})$ on $V$. By the law of total expectation for $|R|$ across $\{I \subseteq R\}$ and $\{I \nsubseteq R\}$ together with Lemma~(lem:hardcore)(1),
\begin{equation}
  \Delta B \;=\; \bigl(p_I(|V| - |I|) + (1 - p_I)|V| - |V|\bigr) - \frac{-p_I |I|}{\rho'} \;=\; p_I |I|\,\frac{1 - \rho'}{\rho'} \;>\; 0.
\end{equation}
Meanwhile $e^{-M_{\rho'}(\cH_1)} = \frac{p_I}{(\rho')^{|I|}} e^{-M_{\rho'}(\cH)}$ and $e^{-M_{\rho'}(\cH_2)} = (1 - p_I) e^{-M_{\rho'}(\cH)}$, whence
\begin{equation}
  \Delta M \;=\; p_I \ln\frac{(\rho')^{|I|}}{p_I} - (1 - p_I)\ln(1 - p_I) \;>\; p_I |I|\,\ln(1/\beta) \;>\; 0.
\end{equation}
Using $-\ln(1 - \rho') \le \frac{\rho'}{1 - \rho'}$ together with~(eq:tree-dB) and~(eq:tree-dM), we deduce $\frac{\Delta M}{-\ln(1 - \rho')} > \ln(1/\beta)\,\Delta B$, so $\Delta \tD < -(\ln(1/\beta) - 1)\Delta B$ and $\Delta \Psi < (\alpha - \lambda_D(\ln(1/\beta) - 1))\Delta B = (\alpha - (1 + d))\Delta B \le 0$ at zero cover cost. Summing the conditional drift inequalities over all internal nodes yields~(eq:tree-drift).

For~(b), take any $J \in \cI(\cH_0) \setminus \{\emptyset\}$ with $p_J^{\cH_0, \rho'} < (c\rho')^{|J|}$. At every leaf $\ell \in \cL_{\mathrm{alive}}(J)$, leaf $\beta$-spreadness gives $p_{J \setminus C_\ell}^{\cH_\ell, \rho'} \ge (\beta\rho')^{|J \setminus C_\ell|} \ge (\beta\rho')^{|J|}$, and on $E_\ell$ we have $J \setminus C_\ell \subseteq R \setminus C_\ell$ if and only if $J \subseteq R$. Summing over the disjoint leaf events $\{E_\ell\}_{\ell \in \cL_{\mathrm{alive}}(J)}$ yields
\begin{align*}
  (\beta\rho')^{|J|} \sum_{\ell \in \cL_{\mathrm{alive}}(J)} \pi_\ell
  &\;\le\; \sum_{\ell \in \cL_{\mathrm{alive}}(J)} \pi_\ell\,p_{J \setminus C_\ell}^{\cH_\ell, \rho'} \\
  &\;=\; \sum_{\ell \in \cL_{\mathrm{alive}}(J)} \Prb_{\mu_{\rho'}^{\cH_0}}(R \in E_\ell \text{ and } J \subseteq R)
  \;\le\; p_J^{\cH_0, \rho'} \;<\; (c\rho')^{|J|},
\end{align*}
and dividing by $(\beta\rho')^{|J|} > 0$ proves~(eq:tree-surv).

For~(c), let $F \in \cF_{\mathrm{surv}}^*(A) \subseteq \cH_A$ and consider any leaf $\ell \in \cL$ with $F \cap D_\ell = \emptyset$. The remainder $F \setminus C_\ell \subseteq V_\ell$ cannot lie in $\cI(\cH_\ell)$, else $C_\ell \cup F \in E_\ell \subseteq \cI(\cH_A)$ would contradict $F \in \cH_A$; thus $F \setminus C_\ell$ contains some edge $F' \in \cH_\ell$.

Suppose every such $F'$ satisfies $|F'| \ge k_{i+1} + 1$. Pick $u_\ell \in F'$ and define $J_\ell := (F' \setminus \{u_\ell\}) \sqcup (F \cap C_\ell)$. Then $u_\ell \in F \setminus J_\ell$ gives $J_\ell \subsetneq F$ with $|J_\ell| \ge |F'| - 1 \ge k_{i+1}$, so $J_\ell \in \cI(\cH_A)$ is $c$-bad by Lemma~(lem:uniform-bad); moreover $J_\ell \cap D_\ell = \emptyset$ and $J_\ell \setminus C_\ell = F' \setminus \{u_\ell\} \in \cI(\cH_\ell)$, placing $\ell \in \cL_{\mathrm{alive}}(J_\ell)$. Union-bounding~(eq:tree-surv) over the at most $\binom{k_i}{\le k_i - k_{i+1}}$ proper subsets $J \subsetneq F$ of size at least $k_{i+1}$ proves~(c).

## Multi-Sub-Step Backward Induction and Proof of Theorem~(thm:main-cover
)

We now assemble Sections~(sec:primitives)--(sec:switching-tree) into a backward induction over the rank thresholds $k_0 > k_1 > \dots > k_s$ (with $\cA^{\le m} := \{E \in \cA : |E| \le m\}$). Three scaling balances lock the schedule and produce the $(\ln N)^2 \ln(er)$ factor in Theorem~(thm:main-cover). First, shrinking rank gradually by $1 - 1/\ln N$ rather than halving keeps the subset-count penalty $\binom{|V|}{\le j} < 2 e^{k_i}$ in Lemma~(lem:cliff-switching) against an $O(1)$ switching base $R_t = \Theta(c\gamma L) > e^{1.265}$, yielding $s < (\ln N)\ln r$ rounds. Second, running $T_{\mathrm{sub}} = \lceil \ln N \rceil$ sub-steps per round (Figure~(fig:substep)) drives per-edge survival from $e^{-1.35 k_i}$ below $(eN)^{-k_i}$ to beat the $N^{k_i}$ union bound over active edges, giving $T_{\mathrm{tot}} = s T_{\mathrm{sub}} = \Theta((\ln N)^2 \ln(er))$. Third, taking $\gamma = 1/(8 T_{\mathrm{tot}})$ preserves $\rho_t \ge \frac{7}{8}\rho_0$ and keeps the cumulative thinning drift $O(1)$---paid at each sub-step by the linear drop $\alpha_t - \alpha_{t+1} = 1/(25 T_{\mathrm{tot}}) > \lambda_D \gamma / (1 - \gamma)$---which forces $L = \Omega(1/\gamma) = \Omega((\ln N)^2 \ln(er))$.

Fix the explicit constants
\begin{equation}
  \beta := e^{-5}, \qquad c := e^{-7}, \qquad d := \frac{1}{25}, \qquad \lambda_D := \frac{1 + d}{\ln(1/\beta) - 1} = \frac{13}{50},
\end{equation}
and $M_* := A_{1/60}(3600) = \frac{60}{59}e^{1/60} \le \frac{3600}{3481} < 1.0342$.

\begin{figure}[t]
\centering
\begin{tikzpicture}[
  >=Stealth,
  box/.style={draw=blue!45!black, fill=blue!4!white, rounded corners=2pt, align=center, font=\footnotesize, inner sep=4.5pt, minimum height=1.05cm},
  sink/.style={draw=blue!45!black, dashed, fill=black!2!white, rounded corners=2pt, align=center, font=\footnotesize, inner sep=4pt}
]
  \node[box] (start) {$(V'_{m-1}, \cH_{m-1}, \rho_t)$\\active rank $\le k_i$};
  \node[box, right=1.8cm of start] (mid) {$(V_m^{\mathrm{mid}}, \cH_m^{\mathrm{mid}}, \rho_{t+1})$\\large $J \subsetneq F \in \cF_{\mathrm{surv}}^*$ $c$-bad};
  \node[box, right=2.05cm of mid] (end) {$(V'_m, \cH_m, \rho_{t+1})$\\next sub-step $m+1$};

  \node[sink, below=1.05cm of mid, xshift=-1.95cm] (cov1) {Cover $\cC_m^{\mathrm{thin}}$:\\$S_m$, $\cF_{\mathrm{top},\crout}$, $\cC_{\mathrm{cliff}}^{\mathrm{top}}$};
  \node[sink, below=1.05cm of end, xshift=-1.45cm] (cov2) {Cover $D_{\ell_m}$ (unit gain)\\parked $\cG_m^{\mathrm{park}}$ ($\le k_{i+1}$)};

  \draw[->, thick, draw=blue!45!black] (start) -- node[above, yshift=2pt, font=\scriptsize, align=center] {$\gamma$-thinning\\(Lem.~(lem:thinning))} (mid);
  \draw[->, thick, draw=blue!45!black] (mid) -- node[above, yshift=2pt, font=\scriptsize, align=center] {$2$-rule tree\\(Thm.~(thm:outer-tree))} node[below, yshift=-2pt, font=\scriptsize, align=center] {survival\\$< e^{-1.35 k_i}$} (end);

  \draw[->, dashed, draw=blue!45!black] (mid.south west) -- node[left, font=\scriptsize, xshift=-3pt] {Lem.~(lem:cliff-switching)} (cov1.north);
  \draw[->, dashed, draw=blue!45!black] (end.south west) -- node[right, font=\scriptsize, xshift=3pt, align=left] {settled\\(Thm.~(thm:outer-tree)(a))} (cov2.north);
\end{tikzpicture}
\caption{One sub-step ($1 \le m \le T_{\mathrm{sub}} = \lceil \ln N \rceil$) inside round $i$ of Proposition~(prop:backward-ind). The potential $\tPsi_t(\cH) = \alpha_t B_{\rho_t}(\cH) + \lambda_D \tD(\cH, \rho_t)$ absorbs both the $\gamma$-thinning drift and all switching and singleton-stripping cover costs, while every active edge survives all $T_{\mathrm{sub}}$ sub-steps with probability below $(e N)^{-k_i}$.}

\end{figure}

**Proposition (Multi-sub-step backward induction).** 
Let $V_0$ be a finite set, let $N \ge 3000$, $1 \le r \le N$, $\rho_0 \in (0, 1)$, and $q > 0$ satisfy $L := \rho_0 / q \ge 40{,}000\,(\ln N)^2 \ln(e r)$ and $r > \frac{7}{28{,}800} L$. Recall the constants~(eq:constants) and $M_* = \frac{60}{59}e^{1/60}$. Define $k_0 := r$ and $k_{i+1} := \lfloor (1 - \frac{1}{\ln N})k_i \rfloor$, stopping at the first index $s \ge 1$ with $k_s \le \frac{7}{28{,}800} L$. Set $T_{\mathrm{sub}} := \lceil \ln N \rceil$, $T_{\mathrm{tot}} := s\,T_{\mathrm{sub}}$, $\gamma := \frac{1}{8 T_{\mathrm{tot}}}$, $\rho_{t+1} := \frac{(1 - \gamma)\rho_t}{1 - \gamma\rho_t}$ ($0 \le t < T_{\mathrm{tot}}$), $\alpha_t := 1 + \frac{T_{\mathrm{tot}} - t}{25 T_{\mathrm{tot}}}$, and $\tPsi_t(\cH) := \alpha_t B_{\rho_t}(\cH) + \lambda_D \tD(\cH, \rho_t)$ ($0 \le t \le T_{\mathrm{tot}}$). Then for every $i \in \{s, s - 1, \dots, 0\}$, every subset $V \subseteq V_0$ with $|V| \le N$, and every pair of antichains $\cG \subseteq \cH \subseteq 2^V \setminus \{\emptyset\}$ with $\rank(\cG) \le k_i$,
\begin{equation}
  \mathcal{P}(i): \qquad \tau_q(\cG) \;\le\; M_*\,q\,\tPsi_{i T_{\mathrm{sub}}}(\cH) + \sum_{a = i}^{s - 1} e^{-k_a}\,q.
\end{equation}

**Proof.** 
We first record the schedule bounds for $N \ge 3000$ ($\ln N \ge \ln 3000 > 8.0063$). For every $0 \le i < s$, we have $k_i > \frac{7}{28{,}800} L \ge \frac{175}{18}(\ln N)^2 \ln(er) > 623.2$, so $k_i \ge 624$, $k_{i+1} \ge 546 \ge 1$, and $\Delta_i := k_i - k_{i+1} \ge 1$. Because $623 < k_{s-1} \le r(1 - \frac{1}{\ln N})^{s-1} < r e^{-(s-1)/\ln N}$ and $(\ln N)\ln 623 > 51 > 1$, we get $s < (\ln N)\ln r < (\ln N)\ln(er)$.

Furthermore $T_{\mathrm{sub}} = \lceil \ln N \rceil < (1 + \frac{1}{\ln 3000})\ln N < \frac{9}{8}\ln N$, so $9 \le T_{\mathrm{tot}} = s T_{\mathrm{sub}} < \frac{9}{8}(\ln N)^2 \ln(er)$, $\gamma = \frac{1}{8 T_{\mathrm{tot}}} \le \frac{1}{72}$, and $\frac{\gamma}{1 - \gamma} = \frac{1}{8 T_{\mathrm{tot}} - 1} \le \frac{9}{71 T_{\mathrm{tot}}}$. Finally, $\rho_{t+1} \ge (1 - \gamma)\rho_t$ and Bernoulli's inequality give $\rho_t \ge (1 - \gamma T_{\mathrm{tot}})\rho_0 = \frac{7}{8}\rho_0$ for all $0 \le t \le T_{\mathrm{tot}}$, and $q = \rho_0 / L < 10^{-6} < 1$.

For the base case $i = s$, the case $\cG = \emptyset$ is immediate. Otherwise $k_s \ge 1$ and $\rho_{T_{\mathrm{tot}}} \ge \frac{7}{8}\rho_0 \ge 3600\,k_s\,q$. Because $\cG \subseteq \cH$ implies $M_{\rho_{T_{\mathrm{tot}}}}(\cG) \le M_{\rho_{T_{\mathrm{tot}}}}(\cH)$, while $\alpha_{T_{\mathrm{tot}}} = 1$ and $\tD \ge 0$, Lemmas~(lem:small-edge)(1) and~(lem:hardcore)(3) give
\[
  \tau_q(\cG) \;\le\; M_*\,q\,\frac{M_{\rho_{T_{\mathrm{tot}}}}(\cG)}{-\ln(1 - \rho_{T_{\mathrm{tot}}})} \;\le\; M_*\,q\,B_{\rho_{T_{\mathrm{tot}}}}(\cH) \;\le\; M_*\,q\,\tPsi_{T_{\mathrm{tot}}}(\cH).
\]

Now assume $\mathcal{P}(i + 1)$ holds for some $0 \le i < s$. Partition $\cG = \cG_0^{\mathrm{act}} \sqcup \cG_0^{\mathrm{park}}$ into $\cG_0^{\mathrm{act}} := \{E \in \cG : |E| > k_{i+1}\}$ and $\cG_0^{\mathrm{park}} := \{E \in \cG : |E| \le k_{i+1}\}$. Initialize $(V_0', \cH_0) := (V, \cH)$ and $\cC_{\mathrm{tot}} := \emptyset$, and mark every $E \in \cG_0^{\mathrm{act}}$ as *active* with representative $F_0(E) := E$. For $m = 1, \dots, T_{\mathrm{sub}}$, put $t := i T_{\mathrm{sub}} + m - 1$ and perform two stages.

In the first stage (thinning and switching), sample $A_m \sim \nu_\gamma(\cH_{m-1}, \rho_t)$, set $S_m := S_{\cH_{m-1}}(A_m)$, $V_m^{\mathrm{mid}} := V_{m-1}' \setminus (A_m \sqcup S_m)$, and $\cH_m^{\mathrm{mid}} := \cH_{m-1, A_m}$, and form $\cK_{A_m}^*$, $\cF_{\mathrm{top}}(A_m)$, $\cF_{\mathrm{top}, \crout}(A_m)$, $\cC_{\mathrm{cliff}}^{\mathrm{top}}(A_m)$, and $\cF_{\mathrm{surv}}^*(A_m)$ relative to $\cG_{\mathrm{rem}} := \cG_{m-1}^{\mathrm{act}} \subseteq \cH_{m-1}$. Add $\cC_m^{\mathrm{thin}} := \{\{u\} : u \in S_m\} \cup \cF_{\mathrm{top}, \crout}(A_m) \cup \cC_{\mathrm{cliff}}^{\mathrm{top}}(A_m)$ to $\cC_{\mathrm{tot}}$.

To update parked edges after thinning, note that every $P \in \cG_{m-1}^{\mathrm{park}}$ disjoint from $S_m$ satisfies $\emptyset \neq P \setminus A_m$ and $(P \setminus A_m) \cap S_m = \emptyset$, so $P \setminus A_m$ contains a lexicographically first minimal edge $P' \in \cH_m^{\mathrm{mid}}$ of size at most $k_{i+1}$; collect these $P'$ together with $(\cK_{A_m}^*)^{\le k_{i+1}}$ into $\cG_m^{\mathrm{park, mid}} \subseteq \cH_m^{\mathrm{mid}}$.

For each active $E \in \cG_0^{\mathrm{act}}$, mark $E$ *settled* if $F_{m-1}(E)$ hits $S_m$ or if $F_{m-1}(E) \setminus A_m$ contains an element of $(\cK_{A_m}^*)^{\le k_{i+1}} \cup \cF_{\mathrm{top}, \crout}(A_m) \cup \cC_{\mathrm{cliff}}^{\mathrm{top}}(A_m)$; otherwise let $F_m^{\mathrm{mid}}(E) \in \cF_{\mathrm{surv}}^*(A_m)$ be the lexicographically first edge of $\cF_{\mathrm{surv}}^*(A_m)$ inside $F_{m-1}(E) \setminus A_m$.

In the second stage (outer tree), run the $2$-rule tree $\cT_m$ of Theorem~(thm:outer-tree) on $(V_m^{\mathrm{mid}}, \cH_m^{\mathrm{mid}})$ at density $\rho_{t+1}$, sample a leaf $\ell_m$ from its leaf distribution $\pi$, add $\{\{u\} : u \in D_{\ell_m}\}$ to $\cC_{\mathrm{tot}}$, and set $(V_m', \cH_m) := (V_{\ell_m}, \cH_{\ell_m})$. Every $P' \in \cG_m^{\mathrm{park, mid}}$ disjoint from $D_{\ell_m}$ contains a lexicographically first $P'' \in \cH_m$ inside $P' \setminus C_{\ell_m}$ ($|P''| \le k_{i+1}$); collect these into $\cG_m^{\mathrm{park}} \subseteq \cH_m$.

For each remaining active $E$ with $F := F_m^{\mathrm{mid}}(E)$, mark $E$ *settled* if $F \cap D_{\ell_m} \neq \emptyset$ or if $F \setminus C_{\ell_m}$ contains some $P'' \in \cH_m$ with $|P''| \le k_{i+1}$ (placing the first such $P''$ into $\cG_m^{\mathrm{park}}$). Otherwise let $F_m(E) \in \cH_m$ be the first edge of $\cH_m$ inside $F \setminus C_{\ell_m}$ (which has size $> k_{i+1}$), and set $\cG_m^{\mathrm{act}} := \{F_m(E) : E \text{ active}\} \subseteq \cH_m$.

Pathwise, $\cC_{\mathrm{tot}} \cup \cG_{T_{\mathrm{sub}}}^{\mathrm{park}} \cup \cG_{T_{\mathrm{sub}}}^{\mathrm{act}}$ covers $\cG$, so
\begin{equation}
  \tau_q(\cG) \;\le\; \Ex\bigl[w_q(\cC_{\mathrm{tot}})\bigr] + \Ex\bigl[\tau_q(\cG_{T_{\mathrm{sub}}}^{\mathrm{park}})\bigr] + \Ex\bigl[w_q(\cG_{T_{\mathrm{sub}}}^{\mathrm{act}})\bigr].
\end{equation}
We bound the three expectations in turn.

To bound the switching and outer-tree cover cost, set $R_t := \frac{c\gamma(\rho_t / q)}{1 - \gamma\rho_t}$. Using $\rho_t \ge \frac{7}{8}\rho_0$, $\gamma = \frac{1}{8 T_{\mathrm{tot}}}$, and $T_{\mathrm{tot}} < \frac{9}{8}(\ln N)^2 \ln(er) \le \frac{9}{320{,}000} L$, we have
\[
  R_t \;>\; \frac{7}{8}\,c\gamma L \;>\; \frac{35{,}000}{9}\,e^{-7} \;>\; 3.546 \;>\; e^{1.265}.
\]
For every $0 \le j \le \Delta_i - 1 < \frac{k_i}{\ln N}$, we have $\binom{|V_{m-1}'|}{\le j} < \frac{N}{N - 1} N^j < 2 e^{k_i}$ and $k_i - j - 1 \ge k_{i+1} > k_i(1 - \frac{1}{\ln 3000} - \frac{1}{624}) > 0.873 k_i$, whence $\binom{|V_{m-1}'|}{\le j} R_t^{-(k_i - j - 1)} < 2 e^{(1 - 1.265 \cdot 0.873) k_i} < 2 e^{-0.1 k_i}$. Summing~(eq:routable-switch) and~(eq:cliff-switch) of Lemma~(lem:cliff-switching) over $0 \le j \le \Delta_i - 1 < k_i$, and using $1 + \frac{1}{1 - e^{-7}} < \frac{5}{2}$, $T_{\mathrm{tot}} < \frac{81}{700} k_i < k_i$, and $5 k_i^2 e^{-0.1 k_i} \le 5 \cdot 624^2 e^{-62.4} < 10^{-20} < \frac{1}{142}$, yields
\begin{equation}
\begin{aligned}
  \Ex_{A_m}\Bigl[w_q\bigl(\cF_{\mathrm{top}, \crout}(A_m)\bigr) + w_q\bigl(\cC_{\mathrm{cliff}}^{\mathrm{top}}(A_m)\bigr)\Bigr]
  &\;\le\; 5 k_i e^{-0.1 k_i}\,q\,B_{\rho_t}(\cH_{m-1}) \\
  &\;<\; \frac{1}{142\,T_{\mathrm{tot}}}\,q\,B_{\rho_t}(\cH_{m-1}).
\end{aligned}
\end{equation}
By Lemma~(lem:thinning) together with $\alpha_t - \alpha_{t+1} = \frac{1}{25 T_{\mathrm{tot}}}$, $\alpha_{t+1} \ge 1$, $\lambda_D = \frac{13}{50}$, $\frac{\gamma}{1 - \gamma} \le \frac{9}{71 T_{\mathrm{tot}}}$, and $\frac{1}{25} - \frac{13}{50}\cdot\frac{9}{71} = \frac{1}{142}$, we have
\begin{equation}
  \tPsi_t(\cH_{m-1}) - \Ex_{A_m}\bigl[\tPsi_{t+1}(\cH_m^{\mathrm{mid}})\bigr] \;\ge\; \Ex_{A_m}\bigl[|S_m|\bigr] + \frac{1}{142\,T_{\mathrm{tot}}}\,B_{\rho_t}(\cH_{m-1}),
\end{equation}
and therefore~(eq:backward-switch-cost) and~(eq:backward-thin-drift) give $\Ex_{A_m}[w_q(\cC_m^{\mathrm{thin}})] \le M_* q\bigl(\tPsi_t(\cH_{m-1}) - \Ex_{A_m}[\tPsi_{t+1}(\cH_m^{\mathrm{mid}})]\bigr)$ since $M_* > 1$. Adding Theorem~(thm:outer-tree)(a) at $\alpha = \alpha_{t+1} \in [1, 1 + d]$ (again using $1 < M_*$) and telescoping over $m = 1, \dots, T_{\mathrm{sub}}$ produces
\begin{equation}
  \Ex\bigl[w_q(\cC_{\mathrm{tot}})\bigr] \;\le\; M_*\,q\Bigl(\tPsi_{i T_{\mathrm{sub}}}(\cH) - \Ex\bigl[\tPsi_{(i+1) T_{\mathrm{sub}}}(\cH_{T_{\mathrm{sub}}})\bigr]\Bigr).
\end{equation}

For the parked term, applying the inductive hypothesis $\mathcal{P}(i + 1)$ pointwise to $\cG_{T_{\mathrm{sub}}}^{\mathrm{park}} \subseteq \cH_{T_{\mathrm{sub}}}$ (which has rank at most $k_{i+1}$) and taking expectations gives
\[
  \Ex\bigl[\tau_q(\cG_{T_{\mathrm{sub}}}^{\mathrm{park}})\bigr] \;\le\; M_*\,q\,\Ex\bigl[\tPsi_{(i+1) T_{\mathrm{sub}}}(\cH_{T_{\mathrm{sub}}})\bigr] + \sum_{a = i+1}^{s - 1} e^{-k_a}\,q.
\]

For the active residual term, set $u := \Delta_i / k_i \in (0, 0.13)$ (as $1 \le \Delta_i < \frac{k_i}{\ln 3000} + 1$). From $\sum_{b=0}^{\Delta_i} \binom{k_i}{b} u^{\Delta_i}(1 - u)^{k_i - \Delta_i} \le \sum_{b=0}^{\Delta_i} \binom{k_i}{b} u^b(1 - u)^{k_i - b} \le 1$, we obtain $\binom{k_i}{\le \Delta_i} \le e^{h_2(u) k_i}$, where $h_2(u) := -u\ln u - (1 - u)\ln(1 - u)$. Since $u \mapsto h_2(u) - 2(1 - u)$ is increasing on $(0, 1/2)$, Theorem~(thm:outer-tree)(c) bounds the conditional survival probability of each active $E$ across one sub-step by
\begin{equation}
  \binom{k_i}{\le \Delta_i}\left(\frac{c}{\beta}\right)^{k_{i+1}} \;\le\; e^{(h_2(0.13) - 2 \cdot 0.87)k_i} \;<\; e^{-1.35 k_i}.
\end{equation}
By the tower property applied to~(eq:backward-surv) across $T_{\mathrm{sub}} = \lceil \ln N \rceil \ge \ln N$ sub-steps (since $1.35 \ln N > \ln N + 2.8 > \ln N + 1$), every $E \in \cG_0^{\mathrm{act}}$ remains active at $T_{\mathrm{sub}}$ with probability strictly less than $(e N)^{-k_i}$. Because $|\cG_0^{\mathrm{act}}| \le \sum_{b=1}^{k_i} \binom{N}{b} < N^{k_i}$ and $q < 1$, we get $\Ex[w_q(\cG_{T_{\mathrm{sub}}}^{\mathrm{act}})] \le N^{k_i}(e N)^{-k_i} q = e^{-k_i} q$. Substituting~(eq:backward-tot-cover), the parked bound, and the active residual bound into~(eq:backward-decomp) proves~(eq:backward-Pi).

**Proof (Proof of Theorem~(thm:main-cover)).** 
Write $\Vact := \Vact(\cF) \subseteq V_0$ and $N := \max(2, |\Vact|)$. If $|\Vact| = 0$, then $\cF = \emptyset$ and both sides vanish. If $|\Vact| = 1$, say $\Vact = \{v_0\}$, then $\cF = \{\{v_0\}\}$, $M_p(\cF) = -\ln(1 - p)$, and $\tau_q(\cF) \le q$, so $\frac{2(-\ln(1-p))}{3q}\tau_q(\cF) \le \frac{2}{3}M_p(\cF) \le M_p(\cF)$.

Assume henceforth that $|\Vact| \ge 2$, so $N = |\Vact| \ge 2$. Restricting the ground set from $V_0$ to $\Vact$ leaves both $M_p(\cF)$ and $\tau_q(\cF)$ unchanged: $W \in \cI_{V_0}(\cF)$ holds if and only if $W \cap \Vact \in \cI_{\Vact}(\cF)$, and truncating any cover $\cC \subseteq 2^{V_0} \setminus \{\emptyset\}$ to $\{S \in \cC : S \subseteq \Vact\}$ preserves coverage without increasing $q$-weight. Put $r_{\mathrm{eff}} := \min(r, N) \in [1, N]$ and replace $\cF$ by $\Min(\cF)$. If $p \ge 30 r q$, then $p \ge 30 r_{\mathrm{eff}} q$, so Lemma~(lem:small-edge)(2) on $\Vact$ at $\rho = p$ directly yields $M_p(\cF) \ge \frac{2(-\ln(1 - p))}{3q}\tau_q(\cF)$.

Assume now that $p \ge C_0(\ln N)^2 \ln(e r)\,q \ge 4 \times 10^5 (\ln N)^2 \ln(e r_{\mathrm{eff}})\,q$. To select a working density $\rho_0 \in (0, 2/3)$ without integration, set $p_0 := \min(p, 2/3) \in (0, 2/3]$, $u_0 := -\ln(1 - p_0) > 0$, and $u_1 := \frac{1}{10}u_0$. By Lemma~(lem:hardcore)(2) and Lagrange's Mean Value Theorem on $[u_1, u_0]$, there exists $u_* \in (u_1, u_0)$ such that $\rho_0 := 1 - e^{-u_*} \in (1 - (1 - p_0)^{1/10}, p_0) \subseteq (0, 2/3)$ satisfies, via $h_{\cF}(u_1) \ge 0$ and Lemma~(lem:hardcore)(3),
\begin{equation}
  B_{\rho_0}(\cF) \;=\; h_{\cF}'(u_*) \;=\; \frac{h_{\cF}(u_0) - h_{\cF}(u_1)}{\frac{9}{10}u_0} \;\le\; \frac{10}{9}\,\frac{M_{p_0}(\cF)}{-\ln(1 - p_0)} \;\le\; \frac{10}{9}\,\frac{M_p(\cF)}{-\ln(1 - p)}.
\end{equation}
If $p \le 2/3$, concavity of $\ln$ gives $(1 - p)^{1/10} \le 1 - \frac{1}{10}p$, hence $\rho_0 > \frac{1}{10}p$; if $p > 2/3$, then $3 \cdot 9^{10} > 10^{10}$ gives $1 - p_0 = \frac{1}{3} < (\frac{9}{10})^{10}$, hence $\rho_0 > \frac{1}{10} > \frac{1}{10}p$. In either case, $L := \rho_0 / q > \frac{p}{10q} \ge 40{,}000\,(\ln N)^2 \ln(e r_{\mathrm{eff}})$.

We now close the three exhaustive cases. First, suppose $N < 3000$ or $r_{\mathrm{eff}} \le \frac{7}{28{,}800} L$. When $2 \le N < 3000$, we have $\frac{L}{3600} \ge \frac{100}{9}(\ln \max(2, r_{\mathrm{eff}}))^2 \ln(e r_{\mathrm{eff}}) > r_{\mathrm{eff}}$ (checked on the four intervals $1 \le r_{\mathrm{eff}} \le 5$, $6 \le r_{\mathrm{eff}} \le 90$, $91 \le r_{\mathrm{eff}} \le 1200$, and $1201 \le r_{\mathrm{eff}} < 3000$, where the left-hand side exceeds $5.33$, $99.4$, $1245$, and $4519$, respectively). Thus $\rho_0 \ge 3600\,r_{\mathrm{eff}}\,q$ in both subcases, so Lemmas~(lem:small-edge)(1) and~(lem:hardcore)(3) give $\tau_q(\cF) \le M_* q B_{\rho_0}(\cF) < 1.0342\,q\,B_{\rho_0}(\cF)$.

Second, suppose $N \ge 3000$, $r_{\mathrm{eff}} > \frac{7}{28{,}800} L$, and $M_{\rho_0}(\cF) \le \frac{1}{50}$. Convexity of $e^x$ on $[0, 1/50]$ gives $e^{M_{\rho_0}(\cF)} - 1 \le 50(e^{1/50} - 1)M_{\rho_0}(\cF)$, so Lemmas~(lem:park-pham) and~(lem:hardcore)(3) yield $\tau_q(\cF) \le 1.20 \cdot 50(e^{1/50} - 1)\,q\,B_{\rho_0}(\cF) < 1.213\,q\,B_{\rho_0}(\cF)$.

Third, suppose $N \ge 3000$, $r_{\mathrm{eff}} > \frac{7}{28{,}800} L$, and $M_{\rho_0}(\cF) > \frac{1}{50}$. By Lemma~(lem:hardcore)(3) and $\rho_0 < 2/3$, we have $B_{\rho_0}(\cF) > \frac{1/50}{\ln 3} > 0.0182$. Proposition~(prop:backward-ind) ($\mathcal{P}(0)$ with $\cG = \cH = \cF$), together with $\tPsi_0(\cF) \le (1 + \frac{1}{25} + \frac{13}{50})B_{\rho_0}(\cF) = \frac{13}{10}B_{\rho_0}(\cF)$ and $\sum_{a=0}^{s-1} e^{-k_a} < (\ln N)^2 e^{-\frac{175}{18}(\ln N)^2} < 10^{-260}$, yields
\[
  \tau_q(\cF) \;\le\; \left(\frac{3600}{3481}\cdot\frac{13}{10} + 10^{-4}\right)q\,B_{\rho_0}(\cF) \;<\; 1.3446\,q\,B_{\rho_0}(\cF).
\]

In all three cases, $\tau_q(\cF) < 1.3446\,q\,B_{\rho_0}(\cF)$, so~(eq:mvt-rho0) yields
\begin{align*}
  \tau_q(\cF) &\;<\; 1.3446\,q\,B_{\rho_0}(\cF) \;\le\; \frac{10}{9}\cdot 1.3446\,\frac{q}{-\ln(1 - p)}\,M_p(\cF) \\
  &\;=\; 1.494\,\frac{q}{-\ln(1 - p)}\,M_p(\cF) \;<\; \frac{3}{2}\,\frac{q}{-\ln(1 - p)}\,M_p(\cF).
\end{align*}
Since $-\ln(1 - p) > p$ for all $p \in (0, 1)$, this establishes~(eq:main-cover-bound) and completes the proof of Theorem~(thm:main-cover).

## Spanning \texorpdfstring{$1$
{1}-Density Universality and Bounded-Degree, Bipartite, and \texorpdfstring{$K_r$}{Kr}-Free Thresholds}

### Proof of Theorem~(thm:spanning
(a) via pre-embedding and fragment covers)

This subsection is the sole place in the paper that invokes an external preprint, namely Lemmas~2.9 and~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26}. Fix $\Delta \ge 2$, $\lambda \ge 1$, and $\varepsilon > 0$, and let $\cU_n(\Delta, \lambda)$ be the set of all simple graphs $H$ on $[n]$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$.

**Proof (Proof of Theorem~(thm:spanning)(a)).** 
We first normalize the edge density so that $p_1(n) \to 0$ and all standing hypotheses of Campos, Morris, Morris, and Riordan~\cite{CMMR26} hold even when $\varepsilon \ge 1$ or $\lambda > 2$. Set $\varepsilon_0 := \min\bigl(\varepsilon, \frac{1}{2\lambda}\bigr) > 0$, so $-\frac{1}{\lambda} + \varepsilon_0 \le -\frac{1}{2\lambda} < 0$, and put $p_*(n) := n^{-1/\lambda + \varepsilon_0} \in (0, 1)$ for $n \ge 2$. Since $p(n) \ge \min(1, n^{-1/\lambda + \varepsilon}) \ge p_*(n)$ and subgraph containment is monotone increasing, edgewise coupling reduces the claim to $G(n, p_*(n))$.

To split the random graph into two independent rounds, set
\[
  p_1(n) \;:=\; 1 - \sqrt{1 - p_*(n)} \;=\; \frac{p_*(n)}{1 + \sqrt{1 - p_*(n)}} \;\in\; \left(\frac{1}{2}\,p_*(n),\; p_*(n)\right),
\]
and sample independent $G_1, G_2 \sim G(n, p_1(n))$ on $[n]$, so that $G_1 \cup G_2$ has the law of $G(n, p_*(n))$ and $p_1(n) \le n^{-1/(2\lambda)} \to 0$.

Now choose $\varepsilon' := \frac{\varepsilon_0}{10} \in (0, \frac{1}{20}] \subset (0, 1)$, $\omega := n^{\varepsilon'}$, $m := n$, and $\delta := \omega^{-1} = n^{-\varepsilon'} \to 0$. For all $n \ge 2^{1/\varepsilon'}$, we have $\frac{1}{2}n^{\varepsilon'} \ge 1$ and hence $p_1(n) \ge n^{-1/\lambda + 9\varepsilon'}$. For every $H \in \cU_n(\Delta, \lambda)$ and every subgraph $F \subseteq H$ with $e(F) \ge 1$, simplicity and~(eq:densities) imply $v(F) \ge 2$ and $v(F) \ge 1 + e(F)/\lambda$, so
\begin{equation}
  n^{v(F)} p_1(n)^{e(F)} \;\ge\; n^{1 + e(F)/\lambda}\cdot n^{(-1/\lambda + 9\varepsilon')e(F)} \;=\; \omega^{9 e(F)} n \;\ge\; \omega^{8 e(F)} m.
\end{equation}
By~(eq:cmmr-density), $\cU_n(\Delta, \lambda)$ is contained in the family $\cH(\Delta, \varepsilon', p_1, m)$ of Definition~2.4 in~\cite{CMMR26}, with $p_1(n) \to 0$ ensuring the small-$p_1$ condition of Lemma~2.3 throughout Section~3 of~\cite{CMMR26}. By Lemma~2.9 of Campos, Morris, Morris, and Riordan~\cite{CMMR26}, the event $\cE_{\mathrm{good}}$ that $G_1$ is $(\delta n, m)$-good for embedding every $H \in \cH(\Delta, \varepsilon', p_1, m)$ satisfies $\Prb_{G_1}(\cE_{\mathrm{good}}) = 1 - o(1)$.

Next, fix $G_1 \in \cE_{\mathrm{good}}$ for sufficiently large $n \ge \max(3, \Delta + 1)$ and fix $H \in \cU_n(\Delta, \lambda)$. On $V_0 := E(K_n)$, consider the fragment hypergraph
\[
  \cF_H(G_1) \;:=\; \bigl\{E(H') \setminus E(G_1) : H' \subseteq K_n,\; H' \cong H\bigr\}.
\]
If $H \subseteq G_1$ (covering $e(H) = 0$), then $\Prb_{G_2}(H \not\subseteq G_1 \cup G_2 \mid G_1) = 0$. Otherwise $\emptyset \notin \cF_H(G_1) \neq \emptyset$ is $r$-bounded with $r := e(H) \in [1, \binom{n}{2}]$ and active vertex count $N \le \binom{n}{2} < n^2$.

Setting $q := \omega^{-6} p_1(n) > 0$, Lemma~2.10 of Campos, Morris, Morris, and Riordan~\cite{CMMR26} yields $\tau_q(\cF_H(G_1)) \ge \delta m = n^{1 - \varepsilon'}$. Since $\ln N < 2\ln n$ and $\ln(er) < 3\ln n$, for all large $n$ we have $p_1(n)/q = n^{6\varepsilon'} \ge C_0 (\ln N)^2 \ln(er)$, so Theorem~(thm:main-cover) gives
\begin{equation}
  M_{p_1(n)}\bigl(\cF_H(G_1)\bigr) \;\ge\; \frac{2\,p_1(n)}{3\,q}\,\tau_q\bigl(\cF_H(G_1)\bigr) \;\ge\; \frac{2}{3}\,n^{1 + 5\varepsilon'} \;=\; \frac{2}{3}\,n^{1 + \varepsilon_0 / 2}.
\end{equation}
Because $|\cU_n(\Delta, \lambda)| \le \sum_{e=0}^{\lfloor \Delta n/2 \rfloor} \binom{\binom{n}{2}}{e} \le (\frac{\Delta n}{2} + 1)n^{\Delta n} \le \exp((\Delta + 1)n\ln n)$ for $n \ge \max(3, \Delta)$, combining~(eq:cmmr-cover) with a union bound on $\cE_{\mathrm{good}}$ gives
\begin{equation}
\begin{aligned}
  \Prb\bigl(\exists H \in \cU_n(\Delta, \lambda),\; H \not\subseteq G(n, p_*(n))\bigr)
  &\;\le\; \Prb(\cE_{\mathrm{good}}^c) + \exp\!\left((\Delta + 1)n\ln n - \frac{2}{3}\,n^{1 + \varepsilon_0/2}\right) \\
  &\;=\; o(1),
\end{aligned}
\end{equation}
proving Theorem~(thm:spanning)(a).

### Bounded-degree and bipartite spanning thresholds

For any fixed simple graph $F$ with $v := v(F) \ge 2$, $e := e(F) \ge 1$, and $\lambda_F := \frac{e}{v - 1}$, letting $H_n$ consist of $\lfloor n/v \rfloor$ vertex-disjoint copies of $F$ plus $n - v\lfloor n/v \rfloor$ isolated vertices, Markov's inequality on the number $X_F$ of labeled copies of $F$ in $G(n, p)$ yields the first-moment bound
\begin{equation}
  \Prb\bigl(H_n \subseteq G(n, p)\bigr) \;\le\; \frac{\Ex[X_F]}{\lfloor n/v \rfloor} \;\le\; 2\,v\,n^{v-1}\,p^e \;=\; 2\,v\bigl(n^{1/\lambda_F} p\bigr)^e,
\end{equation}
which is $o(1)$ whenever $p \ll n^{-1/\lambda_F}$.

**Proof (Proof of Theorem~(thm:spanning)(b)(i)--(ii)).** 
For~(i), any subgraph $F \subseteq H$ with $v := v(F) \ge 2$ and $\Delta(F) \le \Delta$ satisfies $e(F) \le \binom{v}{2} \le \frac{\Delta+1}{2}(v - 1)$ when $v \le \Delta + 1$, and $e(F) \le \frac{\Delta}{2} v = \frac{\Delta}{2}(v - 1) + \frac{\Delta}{2} \le \frac{\Delta+1}{2}(v - 1)$ when $v \ge \Delta + 1$. Applying Theorem~(thm:spanning)(a) at $\lambda = \frac{\Delta+1}{2}$ and~(eq:first-moment) to $F = K_{\Delta+1}$ proves~(i).

For~(ii), if $F \subseteq H$ is bipartite with $v := v(F) \ge 2$ and $\Delta(F) \le \Delta$, then for $2 \le v \le 2\Delta$ Mantel's theorem gives $e(F) \le v^2/4$ and the identity $4\Delta^2(v - 1) - (2\Delta - 1)v^2 = (2\Delta - v)((2\Delta - 1)v - 2\Delta) \ge 0$ yields $\frac{e(F)}{v - 1} \le \frac{\Delta^2}{2\Delta - 1}$; for $v \ge 2\Delta$, $\frac{e(F)}{v - 1} \le \frac{\Delta v}{2(v - 1)} \le \frac{\Delta^2}{2\Delta - 1}$. Applying Theorem~(thm:spanning)(a) at $\lambda = \frac{\Delta^2}{2\Delta - 1}$ and~(eq:first-moment) to $F = K_{\Delta, \Delta}$ proves~(ii).

### Exact \texorpdfstring{$K_r$
{Kr}-free bounded-degree \texorpdfstring{$1$}{1}-density and separation from the Tur\'an ceiling}

Tur\'an's theorem and handshaking bound $m_1(H) \le \lamTur(r, \Delta)$ for every $K_r$-free graph $H$ with $\Delta(H) \le \Delta$. One might expect $\lamKr(r, \Delta) = \lamTur(r, \Delta)$ for all $r$ and $\Delta$, as holds for triangle-free graphs ($r = 3$). In fact, attaining $\lamTur(r, \Delta)$ at $v_{\mathrm{T}}(r, \Delta)$ requires a $\Delta$-regular $K_r$-free graph on $v_{\mathrm{T}}$ vertices whose complement is $(v_{\mathrm{T}} - 1 - \Delta)$-regular with independence number at most $r - 1$; at $\Delta = (r - 2)(q + 1) - 1$ for $r \ge 4$ and even $q \ge 4$, we have $v_{\mathrm{T}} - 1 - \Delta = q$, and closed-neighborhood pigeonhole on the complement forces a $q$-regular triangle-free graph on $2q + 1$ vertices, which cannot exist for $q \ge 3$.

**Proof (Proof of Theorem~(thm:spanning)(b)(iii)).** 
Fix integers $r \ge 3$ ($s := r - 1 \ge 2$) and $\Delta \ge 2$. Writing $v = s q + a$ ($q \ge 0$, $0 \le a \le s - 1$), we have $t_s(v) = \frac{(s - 1)v^2 - a(s - a)}{2s}$ and $t_s(v + 1) - t_s(v) = v - q = \frac{(s - 1)v + a}{s}$.

We first verify monotonicity of $v \mapsto \frac{t_s(v)}{v - 1}$ for $v \ge 2$. Expanding gives
\begin{equation}
  2s\bigl[t_s(v + 1)(v - 1) - t_s(v) v\bigr] \;=\; v\bigl[(s - 1)(v - 2) + 2a\bigr] + a(s - a - 2).
\end{equation}
The right-hand side of~(eq:turan-mono) is nonnegative for $0 \le a \le s - 2$ and equals $(s - 1)(v^2 - 1) > 0$ when $a = s - 1$. Hence $\frac{t_s(v + 1)}{v} \ge \frac{t_s(v)}{v - 1}$ for all $v \ge 2$, strictly when $a = s - 1$.

Next we show that $v_{\mathrm{T}} := v_0 + \ind[2 \nmid \Delta v_0]$ (where $v_0 := \lceil \frac{s\Delta}{s-1} \rceil$) is the unique maximizer of $g(v) := \frac{\min(t_s(v), \lfloor \Delta v / 2 \rfloor)}{v - 1}$ over $v \ge 2$; note $2 \mid \Delta v_{\mathrm{T}}$ always. If $\Delta \le s - 1$, then $v_{\mathrm{T}} = v_0 = \Delta + 1$ with $t_s(\Delta + 1) = \binom{\Delta+1}{2} = \frac{\Delta(\Delta+1)}{2}$, while $g(v) \le \frac{v}{2} < \frac{\Delta+1}{2}$ for $2 \le v \le \Delta$ and $g(v) \le \frac{\Delta v}{2(v-1)} < \frac{\Delta+1}{2}$ for $v \ge \Delta + 2$.

If $\Delta \ge s$ and $(s - 1) \mid \Delta$, write $\Delta = (s - 1)q$ ($q \ge 2$). Then $v_{\mathrm{T}} = v_0 = s q$ and $T(s q, s)$ is $\Delta$-regular, while strict monotonicity at $v = sq - 1$ gives $g(v) < g(s q)$ for $2 \le v \le sq - 1$ and $\frac{\Delta v}{2(v-1)} < g(sq)$ for $v \ge sq + 1$.

In the remaining case $\Delta \ge s$ with $(s - 1) \nmid \Delta$, we have $s \ge 3$ and $\Delta = (s - 1)q + b$ ($q \ge 1$, $1 \le b \le s - 2$). Setting $v_- := s q + b = \Delta + q$ gives $v_0 = v_- + 1 > \Delta$. In $T(v_0, s)$, we have $2 t_s(v_0) = \Delta v_0 + (s - b - 1)q > \Delta v_0$, and for every $v \ge v_0$,
\[
  t_s(v + 1) - t_s(v) \;\ge\; v_0 - q \;=\; \Delta + 1 \;>\; \lfloor \Delta(v + 1)/2 \rfloor - \lfloor \Delta v / 2 \rfloor,
\]
so $g(v) = \frac{\lfloor \Delta v / 2 \rfloor}{v - 1}$ for all $v \ge v_0$. If $2 \nmid \Delta v_0$, then $\frac{\Delta(v_0+1)}{2v_0} - \frac{\Delta v_0 - 1}{2(v_0-1)} = \frac{v_0 - \Delta}{2v_0(v_0-1)} > 0$; for $v > v_{\mathrm{T}}$, $g(v) < g(v_{\mathrm{T}})$.

On the left ($2 \le v \le v_-$), we have $2 t_s(v_-) = \Delta v_- - b(q + 1)$ with $b(q + 1) \ge 2$. Since $v_- > \Delta$, both differences
\begin{align*}
  \frac{\Delta(v_-+1)}{v_-} - \frac{2 t_s(v_-)}{v_- - 1} &\;=\; \frac{b(q+1)v_- - \Delta}{v_-(v_- - 1)}, \\
  \frac{\Delta(v_-+2)}{v_-+1} - \frac{2 t_s(v_-)}{v_- - 1} &\;=\; \frac{b(q+1)(v_-+1) - 2\Delta}{(v_-+1)(v_- - 1)}
\end{align*}
are strictly positive. Thus $v_{\mathrm{T}}$ is the unique maximizer, and $v_{\mathrm{T}} \ge \frac{s\Delta}{s-1}$ gives $\lamTur(r, \Delta) = \frac{\Delta v_{\mathrm{T}}}{2(v_{\mathrm{T}} - 1)} \le \frac{(r-1)\Delta^2}{2((r-1)\Delta - (r-2))}$.

To prove finite attainment, note that every $K_r$-free graph $F$ with $\Delta(F) \le \Delta$ satisfies $m_1(F) \le \lamTur(r, \Delta)$ by Tur\'an's theorem and handshaking. Since $K_{\Delta, \Delta}$ is $K_r$-free with $m_1(K_{\Delta, \Delta}) = \frac{\Delta^2}{2\Delta - 1}$, while any graph $F$ with $\Delta(F) \le \Delta$ and $v(F) > 2\Delta$ obeys $\frac{e(F)}{v(F)-1} \le \frac{\Delta v(F)}{2(v(F)-1)} < \frac{\Delta^2}{2\Delta - 1}$, the supremum $\lamKr(r, \Delta)$ is attained by a finite graph $F_{r, \Delta}^*$ on $2 \le v \le 2\Delta$ vertices, establishing~(eq:kr-free-bounds).

We now verify the exact equality regimes by noting that a $v_{\mathrm{T}}$-vertex graph $F$ is $K_r$-free and $\Delta$-regular if and only if its complement $G := \overline{F}$ is $(v_{\mathrm{T}} - 1 - \Delta)$-regular with independence number $\alpha(G) \le s$. When $\Delta \le s - 1$, take $F = K_{\Delta+1}$; when $(s - 1) \mid \Delta$, take $F = T(s q, s)$ (covering all $r = 3$). When $b = s - 2$ and $2 \nmid \Delta v_0$, $v_{\mathrm{T}} = s(q + 1)$ is even and $T(s(q + 1), s)$ is $(\Delta + 1)$-regular; deleting a $1$-factor (pairing parts if $2 \mid s$, or splitting the first three parts into halves of size $(q + 1)/2$ in a $3$-cycle of matchings and pairing the remaining $s - 3$ parts when $2 \nmid s$, where $2 \mid (q + 1)$) produces a $\Delta$-regular $s$-partite graph.

For the remaining equality regimes, when $q = 1$ ($\Delta = s - 1 + b$, $v_0 = s + b + 1$), take $G = \frac{v_0}{2} K_2$ if $v_{\mathrm{T}} = v_0$ is even, and $G = C_{v_{\mathrm{T}}}$ if $v_{\mathrm{T}} = v_0 + 1$ is even. When $q = 2$ ($\Delta = 2(s - 1) + b$, $v_0 = 2s + t$ with $t := b + 1 \in \{2, \dots, s - 1\}$): if $v_{\mathrm{T}} = v_0$, take
\[
  G \;:=\; \begin{cases}
    t\,C_3 \sqcup C_{2(s - t)} & \text{if } s - t \ge 2, \\
    (s - 2)\,C_3 \sqcup C_5 & \text{if } s - t = 1;
  \end{cases}
\]
if $v_{\mathrm{T}} = v_0 + 1$ is even and $2 \le t \le s - 2$ ($s \ge 5$), write $v_{\mathrm{T}} = 2m \ge 2s + 4$, put $a_4 := m - s \ge 2$ and $L := 2s - m \ge 3$, and take $G := a_4 K_4 \sqcup (K_2 \square C_L)$, which is $3$-regular with $\alpha(G) \le a_4 + L = s$.

Next we prove strict separation $\lamKr(r, \Delta) < \lamTur(r, \Delta)$ for every $r \ge 4$ ($s \ge 3$) and every even $q \ge 4$ at $\Delta = (s - 1)(q + 1) - 1$. Here $v_0 = s(q + 1) - 1$ and $2 \mid \Delta v_0$ (as $q + 1$ is odd and one of $s - 1, s$ is even), so $v_{\mathrm{T}} = v_0$ is the strict unique maximizer of $g(v)$. Suppose for contradiction that a $K_r$-free graph $F$ with $\Delta(F) \le \Delta$ attains $\lamTur(r, \Delta)$; then $v(F) = v_0$ and $F$ is $\Delta$-regular, so $G := \overline{F}$ is $q$-regular on $s(q + 1) - 1$ vertices with $\alpha(G) \le s$.

Let $I = \{x_1, \dots, x_t\}$ be a maximum independent set of $G$ ($t = \alpha(G) \le s$) and set $B_i := \{x_i\} \cup N_G(x_i)$, so $|B_i| = q + 1$. Maximality of $I$ forces $V(G) = \bigcup_{i=1}^t B_i$, whence $s(q + 1) - 1 \le t(q + 1)$, forcing $t = s$ and $\sum_{i=1}^s |B_i| = |V(G)| + 1$.

Thus at most one vertex lies in more than one $B_i$; after relabeling, $B_3, \dots, B_s$ are pairwise disjoint and disjoint from $B_1 \cup B_2$. For each $i \in \{3, \dots, s\}$, any two nonadjacent vertices $y_1, y_2 \in N_G(x_i)$ would make $(I \setminus \{x_i\}) \cup \{y_1, y_2\}$ an independent set of size $s + 1$, so $B_i \cong K_{q+1}$ is a connected component of $G$. Deleting $B_3 \sqcup \dots \sqcup B_s$ leaves a $q$-regular graph $G'$ on $2q + 1$ vertices with $\alpha(G') \le 2$, so $H' := \overline{G'}$ is a $q$-regular triangle-free graph on $2q + 1$ vertices.

Pick any edge $a b \in E(H')$. By triangle-freeness, $N_{H'}(a)$ and $N_{H'}(b)$ are disjoint independent sets of size $q$, leaving a single remaining vertex $\{z\} = V(H') \setminus (N_{H'}(a) \sqcup N_{H'}(b))$. Setting $U_a := N_{H'}(a) \setminus \{b\}$ and $U_b := N_{H'}(b) \setminus \{a\}$ (each of size $q - 1$), all $q$ neighbors of $z$ lie in $U_a \sqcup U_b$, so $d_a := |N_{H'}(z) \cap U_a| \ge 1$ and $d_b := |N_{H'}(z) \cap U_b| \ge 1$ satisfy $d_a + d_b = q$.

Any vertex $u^* \in N_{H'}(z) \cap U_a$ has no neighbors in $N_{H'}(a)$ (triangle-free with $a$) and no neighbors in $N_{H'}(z) \cap U_b$ (triangle-free with $z$). Hence its $q - 2$ neighbors outside $\{a, z\}$ lie inside $U_b \setminus N_{H'}(z)$, forcing $q - 2 \le (q - 1) - d_b$, so $d_b \le 1$. Symmetrically $d_a \le 1$, giving $q = d_a + d_b \le 2$, contradicting $q \ge 4$.

Finally, every pair $(r, \Delta)$ with $\Delta \le 9$ and $(r, \Delta) \neq (4, 9)$ falls into one of the equality regimes established earlier in this proof (specifically, $r = 3$, or $r = 4$ and $\Delta \le 8$, or $r \ge 5$ and $\Delta \le 9$, where $\lfloor \Delta/(r-2) \rfloor \le 2$ unless $r = 5$ and $\Delta = 9$, which satisfies $3 \mid 9$). Hence $(4, 9)$ is the unique counterexample minimizing $\Delta$ and minimizing $r + \Delta$.

At $(r, \Delta) = (4, 9)$, we have $v_{\mathrm{T}} = 14$ and $\lamTur(4, 9) = 63/13$. Checking $v \le 13$ ($t_3(13)/12 = 14/3$), $v = 14$ (at most $62/13$ by the strict separation just established), $v = 15$ ($67/14$), and $v \ge 17$ (at most $153/32$) shows every vertex count $v \neq 16$ falls below $24/5$. At $v = 16$, the value $24/5$ is attained by deleting from $K_{6, 5, 5}$ on $\{a_0, \dots, a_5\} \sqcup \{b_0, \dots, b_4\} \sqcup \{c_0, \dots, c_4\}$ the $13$ edges
\[
  \{b_0 c_0, b_1 c_1, b_2 c_2, b_3 c_3, b_4 c_4, b_3 c_4, b_4 c_3, a_0 b_0, a_1 b_1, a_2 b_2, a_3 c_0, a_4 c_1, a_5 c_2\}.
\]
Combining with Theorem~(thm:spanning)(a) and~(eq:first-moment) applied to $\lfloor n / v(F_{r,\Delta}^*) \rfloor$ disjoint copies of $F_{r,\Delta}^*$ completes the proof.

## Almost-Spanning \texorpdfstring{$k$
{k}-Graph Cover Lemma and Proof of Corollary~(cor:hypergraph-univ)}

### Master almost-spanning \texorpdfstring{$k$
{k}-graph cover lemma}

To embed a bounded-degree $k$-graph while avoiding a low-weight cover $\cC$, we use the Lu--Sz\'ekely local lemma for random injections~\cite{LSz07} (combined with the lopsided Lov\'asz local lemma~\cite{ES91}): given finite sets $U, V$ with $|U| \le |V|$, a uniform random injection $\phi \in \Inj(U, V)$, and events $A_i := \{\phi|_{U_i} = g_i\}$ ($i \in I$) for injections $g_i : U_i \to V$ ($U_i \subseteq U$), let $\Gamma$ be the conflict graph on $I$ joining $i \neq j$ whenever $(U_i \cap U_j) \cup (g_i(U_i) \cap g_j(U_j)) \neq \emptyset$. If there exist $x_i \in [0, 1)$ satisfying $\Prb(A_i) \le x_i \prod_{j \in \Gamma(i)}(1 - x_j)$ for all $i \in I$, then $\Prb\bigl(\bigcap_{i \in I} A_i^c\bigr) \ge \prod_{i \in I}(1 - x_i) > 0$.

**Lemma.** 
Let $k \ge 2$ and $\Delta \ge 1$ be integers, let $H$ be a $k$-graph with $\Delta(H) \le \Delta$, and let $C$ be a $k$-graph without isolated vertices having $e(C) = t \ge 1$ edges and $u(C) = u \ge 1$ connected components (in its $2$-section). Let $\Emb(C, H)$ be the set of injective homomorphisms $\theta : V(C) \hookrightarrow V(H)$ mapping edges of $C$ into $E(H)$. Then $|\Emb(C, H)| \le v(H)^u (\Delta(k - 1)!)^t$, and for every $w \in V(C)$ and $z \in V(H)$, $|\{\theta \in \Emb(C, H) : \theta(w) = z\}| \le v(H)^{u - 1}(\Delta(k - 1)!)^t$.

**Proof.** 
Factoring over the $u$ connected components reduces both assertions to showing that for a connected $k$-graph $D$ with $e(D) = t_0 \ge 1$ and no isolated vertices, at most $(\Delta(k - 1)!)^{t_0}$ embeddings $\theta \in \Emb(D, H)$ satisfy $\theta(w_0) = z_0$.

Fix linear orders on $V(D)$ and $E(D)$, initialize $W_0 := \{w_0\}$, let $e_1$ be the first edge containing $a_1 := w_0$, put $W_1 := e_1$, and while $W_j \subsetneq V(D)$, pick the first edge $e_{j+1} \in E(D)$ meeting both $W_j$ and $V(D) \setminus W_j$ (guaranteed by $2$-section connectedness), pick the first $a_{j+1} \in e_{j+1} \cap W_j$, and set $W_{j+1} := W_j \cup e_{j+1}$. This stops at $W_s = V(D)$ with $1 \le s \le t_0$. Starting from $\theta(w_0) = z_0$, at each step $j = 1, \dots, s$ there are at most $\Delta$ edges $f_j = \theta(e_j) \in E(H)$ containing $\theta(a_j)$ and, once $f_j$ is chosen, at most $d_j! \le (k - 1)!$ bijections $e_j \setminus W_{j-1} \to f_j \setminus \theta(e_j \cap W_{j-1})$ ($1 \le d_j \le k - 1$), giving at most $(\Delta(k - 1)!)^s \le (\Delta(k - 1)!)^{t_0}$ rooted embeddings.

In the next theorem we leave the parameter $m \ge \tilde{n}$ free so that a single statement supplies both Corollary~(cor:hypergraph-univ) (at $m = \tilde{n}$) and Corollary~(cor:lower-tails) (at $m = \Phi_H(n, \tilde{q})$). To avoid a cheap cover $\cC$, we delete all host vertices of large $w_{q/2}$-weight: halving $q$ leverages $t 2^{-t} \le 1/2$ to absorb the vertex-multiplicity factor $v(C) \le k e(C)$ while keeping the deleted set $X$ smaller than $\frac{\eta}{2}\tilde{n}$, so $H$ still embeds into $V_{\mathrm{host}} \setminus X$ via the Lu--Sz\'ekely local lemma.

**Theorem (Master almost-spanning $k$-graph cover lemma).** 
Let $k \ge 2$ and $\Delta \ge 1$ be integers, $\eta \in (0, 1)$, $|V_{\mathrm{host}}| = \tilde{n} \ge 1$, and let $H$ be a $k$-graph with $v(H) \le (1 - \eta)\tilde{n}$, $\Delta(H) \le \Delta$, and $e(H) \ge 1$. Recall $K_1(k, \Delta) = 16\,\Delta\,(k - 1)!\,11^k$. For every $q > 0$ and $m \ge \tilde{n}$ satisfying $\tilde{n}^{v(F)} q^{e(F)} \ge K_1(k, \Delta)^{e(F)} m$ for all $F \subseteq H$ with $e(F) \ge 1$, the copy hypergraph $\cF_H(V_{\mathrm{host}}) := \{\{\phi(e) : e \in E(H)\} : \phi \in \Inj(V(H), V_{\mathrm{host}})\}$ satisfies $\tau_q(\cF_H(V_{\mathrm{host}})) \ge \frac{\eta}{k}\,m$.

**Proof.** 
Since $e(H) \ge 1$ and $v(H) \le (1 - \eta)\tilde{n} < \tilde{n}$, we have $\tilde{n} > v(H) \ge k \ge 2$, so $\tilde{n} \ge 3$ and $\cF_H(V_{\mathrm{host}}) \neq \emptyset$.

When $\tilde{n} < 16$, induction on $k \ge 2$ shows $K_1(k, \Delta) \ge 16(k - 1)! 11^k > 16^k$. Applying the density hypothesis to a single edge $F_0 \subseteq H$ ($v = k, e = 1$) gives $q \ge K_1(k, \Delta) m / \tilde{n}^k > (16/\tilde{n})^k m > m \ge 3 > 1$, so every nonempty cover element $C$ satisfies $q^{|C|} \ge q > \frac{\eta}{k} m$.

Assume now that $\tilde{n} \ge 16$, and suppose for contradiction that some cover $\cC \subseteq 2^{\binom{V_{\mathrm{host}}}{k}} \setminus \{\emptyset\}$ of $\cF_H(V_{\mathrm{host}})$ has $w_q(\cC) < \frac{\eta}{k} m$. View each $C \in \cC$ as a $k$-graph without isolated vertices (so $v(C) \le k e(C)$), put $\cC_v := \{C \in \cC : v \in V(C)\}$, and delete the heavy vertex set $X := \{v \in V_{\mathrm{host}} : w_{q/2}(\cC_v) \ge m / \tilde{n}\}$. Because $t 2^{-t} \le 1/2$ for all integers $t \ge 1$,
\begin{equation}
  |X|\,\frac{m}{\tilde{n}} \;\le\; \sum_{v \in V_{\mathrm{host}}} w_{q/2}(\cC_v) \;=\; \sum_{C \in \cC} v(C)\left(\frac{q}{2}\right)^{e(C)} \;\le\; \frac{k}{2}\,w_q(\cC) \;<\; \frac{\eta}{2}\,m.
\end{equation}
From~(eq:heavy-verts), we obtain $|X| < \frac{\eta}{2}\tilde{n}$ and $n' := |V'| > (1 - \frac{\eta}{2})\tilde{n} > \max(v(H), \frac{1}{2}\tilde{n})$ for $V' := V_{\mathrm{host}} \setminus X$.

Sample $\phi \sim \mathrm{Unif}(\Inj(V(H), V'))$. Let $\cT$ be the set of triples $\tau = (B, C, \psi)$ where $C \in \cC$ satisfies $V(C) \subseteq V'$, $B \subseteq H$ has no isolated vertices, and $\psi : V(B) \xrightarrow{\sim} V(C)$ is an isomorphism $B \cong C$. Define $A_\tau := \{\phi|_{V(B)} = \psi\}$ and $x_\tau := 2^{v(B)}\Prb(A_\tau) = 2^{v(B)}/(n')_{v(B)}$. Since $v \mapsto e^v (n')_v / (n')^v$ is log-concave on $\{0, \dots, n'\}$ with values $1$ at $v = 0$ and $e^{n'} n'! / (n')^{n'} > 1$ at $v = n'$, we have $(n')_{v(B)} \ge (n'/e)^{v(B)}$. Together with $n' > \tilde{n}/2$ and $4e < 11$, this gives $x_\tau \le (2e/n')^{v(B)} < (11/\tilde{n})^{v(B)} \le (11/16)^2 < 1/2$.

For any $z \in V(H) \sqcup V'$ and integers $v, t, u \ge 1$, let $N_z(v, t, u)$ be the number of triples $\tau = (B, C, \psi) \in \cT$ touching $z$ with $(v(B), e(B), u(B)) = (v, t, u)$. If $z \in V'$, then $w_{q/2}(\cC_z) < m/\tilde{n}$ allows fewer than $(2/q)^t (m/\tilde{n})$ choices of $C \in \cC_z$ with $e(C) = t$, and for each $C$ Lemma~(lem:emb-count) gives at most $\tilde{n}^u (\Delta(k - 1)!)^t$ embeddings $\theta = \psi^{-1} \in \Emb(C, H)$. If $z \in V(H)$, there are at most $\tilde{n}$ choices of $w = \psi(z) \in V'$, fewer than $(2/q)^t(m/\tilde{n})$ choices of $C \in \cC_w$, and by Lemma~(lem:emb-count) at most $\tilde{n}^{u-1}(\Delta(k - 1)!)^t$ rooted embeddings $\theta \in \Emb(C, H)$ with $\theta(w) = z$. Thus in both cases $N_z(v, t, u) \le (2\Delta(k - 1)!/q)^t \tilde{n}^{u-1} m$.

Multiplying the density hypothesis across the $u$ connected components of $B$ yields $\tilde{n}^v q^t \ge K_1(k, \Delta)^t m^u$, hence $q^{-t} \le K_1(k, \Delta)^{-t} \tilde{n}^v m^{-u}$ and (since $m \ge \tilde{n}$ and $u \ge 1$) $N_z(v, t, u) \le (2\Delta(k - 1)! / K_1(k, \Delta))^t \tilde{n}^v$. Multiplying by $x_\tau < (11/\tilde{n})^v$ and summing over $k \le v \le k t$, $1 \le u \le t$, and $1 \le t \le e(H)$ (using $\sum_{v=k}^{kt} 11^v < \frac{11}{10} 11^{kt}$ and $\frac{2\Delta(k - 1)! 11^k}{K_1(k, \Delta)} = \frac{1}{8}$) gives
\begin{equation}
  \sum_{\tau \in \cT : z \in \tau} x_\tau \;<\; \frac{11}{10} \sum_{t = 1}^{e(H)} t\left(\frac{1}{8}\right)^t \;<\; \frac{11}{10}\cdot\frac{8}{49} \;=\; \frac{44}{245} \;<\; \frac{1}{4}.
\end{equation}
Every $\tau' \in \Gamma(\tau_0)$ touches at least one of the $2 v(B_0)$ vertices in $V(B_0) \sqcup V(C_0)$, so~(eq:lll-sum) implies $\sum_{\tau' \in \Gamma(\tau_0)} x_{\tau'} < v(B_0)/2$. Because $1 - x \ge 4^{-x}$ on $[0, 1/2]$, we have
\[
  x_{\tau_0} \prod_{\tau' \in \Gamma(\tau_0)} (1 - x_{\tau'}) \;>\; x_{\tau_0}\,4^{-v(B_0)/2} \;=\; \Prb(A_{\tau_0}).
\]
By the Lu--Sz\'ekely local lemma~\cite{LSz07,ES91}, there exists an injection $\phi \in \bigcap_{\tau \in \cT} A_\tau^c$ whose image $\phi(E(H)) \in \cF_H(V_{\mathrm{host}})$ avoids every $C \in \cC$, a contradiction.

### Exact maximum \texorpdfstring{$1$
{1}-density \texorpdfstring{$\lambda_{\max}(k, \Delta)$}{lambda\_max(k, Delta)} and proof of Corollary~(cor:hypergraph-univ)}

**Theorem.** 
Let $k \ge 2$ and $\Delta \ge 1$ be integers, let $v_0 \ge k$ be maximal with $\binom{v_0 - 1}{k - 1} \le \Delta$, and set $v_1 := k\lceil (v_0 + 1)/k \rceil$. Then
\begin{equation}
\begin{aligned}
  \max_{H : \Delta(H) \le \Delta} m_1(H) \;=\; \lambda_{\max}(k, \Delta)
  &\;=\; \max\!\left(\frac{\binom{v_0}{k}}{v_0 - 1},\; \max_{v_0 + 1 \le v \le v_1} \frac{\lfloor \Delta v / k \rfloor}{v - 1}\right) \\
  &\;\le\; \frac{\Delta\,v_0}{k(v_0 - 1)} \;\le\; \frac{\Delta}{k - 1},
\end{aligned}
\end{equation}
attained by a finite $k$-graph $F^*$ with $\Delta(F^*) \le \Delta$ (and equal to $m_1(K_m^{(k)}) = \frac{\Delta m}{k(m - 1)}$ whenever $\Delta = \binom{m - 1}{k - 1}$).

**Proof.** 
Because $k \mid v_1$, every $v > v_1$ obeys $\frac{\lfloor \Delta v / k \rfloor}{v - 1} \le \frac{\Delta v}{k(v - 1)} < \frac{\Delta v_1}{k(v_1 - 1)} = \frac{\lfloor \Delta v_1 / k \rfloor}{v_1 - 1}$, confining the tail maximum to $\{v_0 + 1, \dots, v_1\}$. Any $k$-graph $F$ with $\Delta(F) \le \Delta$ and $v := v(F) \ge k$ has $e(F) \le \min\bigl(\binom{v}{k}, \lfloor \Delta v / k \rfloor\bigr)$. For $k \le v \le v_0$, $g(v) := \frac{\binom{v}{k}}{v - 1}$ satisfies $\frac{g(v + 1)}{g(v)} = \frac{v^2 - 1}{v^2 - (k - 1)v} > 1$, so $g(v) \le g(v_0)$. This establishes $m_1(H) \le \lambda_{\max}(k, \Delta) \le \frac{\Delta v_0}{k(v_0 - 1)} \le \frac{\Delta}{k - 1}$ (as $v_0 \ge k$ implies $(k - 1)v_0 \le k(v_0 - 1)$).

For attainment, if $\lambda_{\max}(k, \Delta)$ is achieved at $v_0$, take $F^* = K_{v_0}^{(k)}$ (covering $\Delta = \binom{m - 1}{k - 1}$, where $v_0 = m$). Otherwise $\lambda_{\max}(k, \Delta) = \frac{e^*}{v^* - 1}$ for some $v^* \in \{v_0 + 1, \dots, v_1\}$ and $e^* := \lfloor \Delta v^* / k \rfloor < \frac{v^*}{k}\binom{v^* - 1}{k - 1} = \binom{v^*}{k}$.

Among all $k$-graphs on $[v^*]$ with $e^*$ edges, choose $F^*$ minimizing $\sum_{u=1}^{v^*} \deg_{F^*}(u)^2$. If $\Delta(F^*) > \Delta$, then $\sum_u \deg_{F^*}(u) = k e^* \le \Delta v^*$ provides vertices $x, y$ with $\deg(x) \ge \Delta + 1$ and $\deg(y) \le \Delta - 1$, hence a $(k - 1)$-set $S \subseteq [v^*] \setminus \{x, y\}$ with $S \cup \{x\} \in E(F^*)$ and $S \cup \{y\} \notin E(F^*)$. Replacing $S \cup \{x\}$ by $S \cup \{y\}$ changes $\sum_u \deg(u)^2$ by $2(\deg(y) - \deg(x) + 1) \le -2 < 0$, a contradiction. Thus $\Delta(F^*) \le \Delta$ and $m_1(F^*) = \lambda_{\max}(k, \Delta)$.

**Proof (Proof of Corollary~(cor:hypergraph-univ)).** 
If $p = 1$, $e(H) = 0$, or $0 < \lambda < \frac{1}{k - 1}$ (which forces $e(H) = 0$), every $H$ on at most $(1 - \eta)|U|$ vertices embeds into $G[U]$ deterministically. Assume $\lambda \ge \frac{1}{k - 1}$, $n \ge n_0(k, \Delta, \eta, \alpha)$, and $p \in (0, 1)$ with $p \ge C_{k, \Delta, \alpha}(\ln n)^3 n^{-1/\lambda}$. Fix $U \subseteq [n]$ of size $\tilde{n} := |U| \ge \alpha n$ and any $k$-graph $H$ on $[v]$ with $v \le (1 - \eta)\tilde{n}$, $\Delta(H) \le \Delta$, $m_1(H) \le \lambda$, and $e(H) \ge 1$. Then $k \le v < \tilde{n} \le n$, so $\tilde{n} \ge k + 1 \ge 3 > e$.

On $V_0 := \binom{U}{k}$, we have $N := \binom{\tilde{n}}{k} \in [3, n^k)$ and $1 \le r := e(H) \le N < n^k$, giving $\ln N < k \ln n$ and $\ln(e r) < (k + 1)\ln n$. Setting $q := \frac{p}{C_0 k^2(k + 1)(\ln n)^3} > 0$ ensures $\frac{p}{q} > C_0(\ln N)^2 \ln(e r)$ and, since $1/\lambda \le k - 1$ and $\alpha \in (0, 1]$,
\[
  q \;\ge\; K_1(k, \Delta)\,\alpha^{-(k - 1)}\,n^{-1/\lambda} \;\ge\; K_1(k, \Delta)\,(\alpha n)^{-1/\lambda} \;\ge\; K_1(k, \Delta)\,\tilde{n}^{-1/\lambda}.
\]
For every $F \subseteq H$ with $e(F) \ge 1$, $v(F) - 1 \ge e(F)/\lambda$ gives $\tilde{n}^{v(F)} q^{e(F)} \ge K_1(k, \Delta)^{e(F)} \tilde{n}$. Theorem~(thm:master-cover) ($m = \tilde{n}$) yields $\tau_q(\cF_H(U)) \ge \frac{\eta}{k}\tilde{n} \ge \frac{\eta\alpha}{k} n$, and Theorem~(thm:main-cover) gives
\begin{equation}
  M_p\bigl(\cF_H(U)\bigr) \;\ge\; \frac{2p}{3q}\,\tau_q\bigl(\cF_H(U)\bigr) \;\ge\; \frac{2}{3}\,C_0\,k(k + 1)\,\eta\,\alpha\,n\,(\ln n)^3.
\end{equation}
For $n \ge \max(3, \Delta)$, we have $2^n < n^n \le n^{2n - 3}$, so the number of pairs $(U, H)$ with $U \subseteq [n]$ and $H$ on $[v]$ ($k \le v \le n$, $1 \le e \le \lfloor \Delta v / k \rfloor \le \frac{\Delta n}{k}$) is at most
\[
  2^n \cdot n \cdot (\Delta n)\cdot n^{\Delta n} \;<\; n^{(\Delta + 2)n} \;=\; \exp\bigl((\Delta + 2)\,n\ln n\bigr).
\]
Because $n \ge n_0(k, \Delta, \eta, \alpha)$ gives $\Delta + 2 \le \frac{1}{3}C_0 k(k + 1)\eta\alpha(\ln n)^2$, combining~(eq:hyper-univ-M) with a union bound over all $(U, H)$ bounds the failure probability by $\exp\bigl(-\frac{1}{3}C_0 k(k + 1)\eta\alpha\,n(\ln n)^3\bigr)$.

Parts~(i) and~(ii) follow from $v(F) \ge (k - 1)e(F) + 1$ for loose $k$-hyperforests, Theorem~(thm:lambda-max) (giving~(eq:lambda-max-cor) via~(eq:lambda-max-thm)), and Markov's inequality on $\lfloor (1 - \eta)n / v(F^*) \rfloor$ vertex-disjoint copies of $F^*$.

## Convex Interpolation and Proof of Corollary~(cor:lower-tails
)

To lower-bound Janson's functional $\Phi_H(n, \tilde{q})$ uniformly over the family $\cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k)$, we combine the two linear constraints $v \ge 1 + e/\lambda_1$ (from $m_1(H) \le \lambda_1$) and $v \ge k + (e - 1)/\lambda_k$ (from $m_{(k)}(H) \le \lambda_k$). Above $\tilde{q} = n^{-1/\lambda_k}$, the $m_{(k)}$ bound forces single-edge subgraphs ($e = 1$) to minimize $n^v \tilde{q}^e$ at $n^k \tilde{q}$, so the polylogarithmic loss in $\tilde{q} = p / (C_{k, \Delta}(\ln n)^3)$ cancels identically in the product $\frac{p}{\tilde{q}} \cdot n^k \tilde{q} = n^k p$; in the intermediate window $n^{-1/\lambda_1} \le \tilde{q} < n^{-1/\lambda_k}$, a convex combination of the two linear inequalities eliminates $e$ and yields the exact power-law interpolation $\Psi_{k; \lambda_1, \lambda_k}(n, \tilde{q})$.

**Lemma.** 
Let $k \ge 2$, $n \ge 2$, $\lambda_1 \ge \frac{1}{k - 1}$, $\lambda_k \ge 0$, and let $H$ be a $k$-graph with $e(H) \ge 1$, $m_1(H) \le \lambda_1$, and $m_{(k)}(H) \le \lambda_k$. For every $\tilde{q} \ge n^{-1/\lambda_1}$, define
\begin{equation}
  \Psi_{k;\lambda_1,\lambda_k}(n, \tilde{q}) \;:=\;
  \begin{cases}
    n^k\,\tilde{q} & \text{if } \lambda_k \le \lambda_1 \text{ or } \tilde{q} \ge n^{-1/\lambda_k}, \\[3pt]
    n\,(n\,\tilde{q}^{\lambda_1})^\beta & \text{if } \lambda_k > \lambda_1 \text{ and } n^{-1/\lambda_1} \le \tilde{q} < n^{-1/\lambda_k},
  \end{cases}
\end{equation}
where $\beta := \frac{(k - 1)\lambda_k - 1}{\lambda_k - \lambda_1} > 0$. Then $\Phi_H(n, \tilde{q}) \ge \Psi_{k;\lambda_1,\lambda_k}(n, \tilde{q}) \ge n$.

**Proof.** 
Fix $F \subseteq H$ with $e := e(F) \ge 1$ and $v := v(F) \ge k$, and set $\alpha := -\log_n \tilde{q} \le 1/\lambda_1$, so $\log_n(n^v \tilde{q}^e) = v - \alpha e$. Always $v \ge 1 + e/\lambda_1$, and whenever $e \ge 2$ we have $v > k$, $\lambda_k > 0$, and $v \ge k + (e - 1)/\lambda_k$.

If $\lambda_k \le \lambda_1$ or $\tilde{q} \ge n^{-1/\lambda_k}$, then for $e = 1$ we have $n^v \tilde{q}^e \ge n^k \tilde{q}$, while for $e \ge 2$ we have $\alpha \le 1/\lambda_k$ and hence $n^{1/\lambda_k}\tilde{q} \ge 1$, so $n^v \tilde{q}^e = n^k \tilde{q}\cdot n^{v - k}\tilde{q}^{e - 1} \ge n^k \tilde{q}(n^{1/\lambda_k}\tilde{q})^{e - 1} \ge n^k \tilde{q} \ge n^{k - 1/\lambda_1} \ge n$.

If $\lambda_k > \lambda_1$ and $n^{-1/\lambda_1} \le \tilde{q} < n^{-1/\lambda_k}$, put $\theta := \frac{\alpha - 1/\lambda_k}{1/\lambda_1 - 1/\lambda_k} \in (0, 1]$, so $1 - \theta = \frac{\lambda_k(1 - \alpha\lambda_1)}{\lambda_k - \lambda_1} \in [0, 1)$ and $\frac{\theta}{\lambda_1} + \frac{1 - \theta}{\lambda_k} = \alpha$. When $e \ge 2$, taking the convex combination gives
\begin{equation}
  v - \alpha e \;\ge\; \theta\!\left(1 + \frac{e}{\lambda_1}\right) + (1 - \theta)\!\left(k + \frac{e - 1}{\lambda_k}\right) - \alpha e \;=\; 1 + (1 - \theta)\!\left(k - 1 - \frac{1}{\lambda_k}\right) \;=\; 1 + \beta(1 - \alpha\lambda_1).
\end{equation}
When $e = 1$, $(v - \alpha) - \bigl[1 + (1 - \theta)(k - 1 - 1/\lambda_k)\bigr] \ge \theta(k - 1 - 1/\lambda_1) \ge 0$. Exponentiating~(eq:convex-comb) (and the $e = 1$ bound) in base $n$ yields $n^v \tilde{q}^e \ge n(n\tilde{q}^{\lambda_1})^\beta \ge n$.

**Proof (Proof of Corollary~(cor:lower-tails)).** 
For~(a), the case $p = 1$ is trivial. For $p \in (0, 1)$, $e(H) \ge 1$ and $v(H) \le (1 - \eta)n$ force $n \ge k + 1 \ge 3 > e$, $N := \binom{n}{k} \in [3, n^k)$, and $1 \le r := e(H) \le N < n^k$, so $(\ln N)^2 \ln(e r) < k^2(k + 1)(\ln n)^3$. Setting
\[
  q \;:=\; K_1(k, \Delta)\,\tilde{q} \;=\; \frac{p}{C_0 k^2(k + 1)(\ln n)^3}
\]
gives $p/q > C_0(\ln N)^2 \ln(e r)$ and $\Phi_H(n, q/K_1(k, \Delta)) = \Phi_H(n, \tilde{q}) \ge n$. Applying Theorem~(thm:master-cover) with $m = \Phi_H(n, \tilde{q})$ yields $\tau_q(\cF_H([n])) \ge \frac{\eta}{k}\Phi_H(n, \tilde{q})$, and Theorem~(thm:main-cover) gives
\begin{equation}
  M_p\bigl(\cF_H([n])\bigr) \;\ge\; \frac{2p}{3q}\,\tau_q\bigl(\cF_H([n])\bigr) \;=\; c_{k, \eta}^{\mathrm{J}}\,(\ln n)^3\,\Phi_H(n, \tilde{q}),
\end{equation}
which exponentiates to~(eq:janson-indiv). For the lower bound when $p \in (0, 1/2]$, take any $F_* \subseteq H$ with $e(F_*) \ge 1$; deleting isolated vertices leaves at most $n^{v(F_*)}$ copies of $F_*$ in $K_n^{(k)}$. By Harris's inequality applied to the decreasing copy-avoidance events and $1 - x \ge e^{-2x}$ on $[0, 1/2]$, we obtain $\Prb(H \not\subseteq G^{(k)}(n, p)) \ge (1 - p^{e(F_*)})^{n^{v(F_*)}} \ge \exp(-2 n^{v(F_*)} p^{e(F_*)})$, and maximizing over $F_*$ gives $\exp(-2\Phi_H(n, p))$.

For~(b), every $H$ with $e(H) = 0$ embeds deterministically. Let $\cU^+ \subseteq \cU_{k, \Delta, \eta}(n; \lambda_1, \lambda_k)$ be the subfamily with $e(H) \ge 1$, represented on $[v]$ ($k \le v \le n - 1$). By Lemma~(lem:convex-interp) (with~(eq:psi-interp)) and~(eq:lower-tail-M), every $H \in \cU^+$ obeys
\[
  \Prb\bigl(H \not\subseteq G^{(k)}(n, p)\bigr) \;\le\; \exp\!\left(-c_{k, \Delta, \eta}^{\mathrm{Pois}}\,\frac{p}{\tilde{q}}\,\Psi_{k;\lambda_1,\lambda_k}(n, \tilde{q})\right).
\]
For $n \ge \max(3, \Delta)$, we count $|\cU^+| \le \sum_{v=k}^{n-1}\sum_{e=1}^{\lfloor \Delta n/k \rfloor} \binom{\binom{v}{k}}{e} \le n \cdot (\Delta n) \cdot n^{\Delta n} \le n^{\Delta n + 3} \le \exp((\Delta + 1)n\ln n)$. Since $n \ge n_0(k, \Delta, \eta)$ gives
\[
  (\Delta + 1)\,n\ln n \;\le\; \frac{1}{2}\,c_{k, \eta}^{\mathrm{J}}\,(\ln n)^3\,n \;\le\; \frac{1}{2}\,c_{k, \Delta, \eta}^{\mathrm{Pois}}\,\frac{p}{\tilde{q}}\,\Psi_{k;\lambda_1,\lambda_k}(n, \tilde{q}),
\]
a union bound over $\cU^+$ establishes~(eq:univ-tail-interp) and~(eq:univ-tail-pois), with $\frac{p}{\tilde{q}}\cdot n^k\tilde{q} = n^k p$ cancelling $C_{k, \Delta}(\ln n)^3$ identically in the Poisson regime.

## Spread Large Deviations, Question~7.1, Benchmarks, and Linear-in-\texorpdfstring{$K_*$
{K*} Containers}

### Proof of Corollary~(cor:spread-cs71
)

**Proof (Proof of Corollary~(cor:spread-cs71)).** 
For part~(i), every integral cover $\cC \subseteq 2^{V_0} \setminus \{\emptyset\}$ of $\cF$ induces a fractional cover $y_S := \ind_{S \in \cC}$ of weight $w_{q_0}(\cC)$, so $\tau_{q_0}^*(\cF) \le \tau_{q_0}(\cF)$, and chaining this with Theorem~(thm:main-cover) yields~(eq:spread-ld). When $\cF \neq \emptyset$ carries a $(q_0, W)$-spread probability measure $\mu$, interchanging the two finite sums for any fractional cover $y$ gives
\begin{equation}
  1 \;=\; \sum_{E \in \cF} \mu(E) \;\le\; \sum_{E \in \cF} \mu(E)\sum_{\emptyset \neq S \subseteq E} y_S \;=\; \sum_{\emptyset \neq S \subseteq V_0} y_S \sum_{\substack{E \in \cF \\ S \subseteq E}} \mu(E) \;\le\; \sum_{\emptyset \neq S \subseteq V_0} y_S\,W^{-1} q_0^{|S|}.
\end{equation}
Multiplying~(eq:weak-duality) by $W$ and taking the infimum over $y$ gives $W \le \tau_{q_0}^*(\cF) \le \tau_{q_0}(\cF)$, establishing the spread-measure bound.

For part~(ii), note that $\cF[V_p] = \emptyset$ holds if and only if $V_p \in \cI(\cF)$, and active-vertex truncation ensures that $\tau_q(\cF)$ is attained by a cover $\cG \subseteq 2^{\Vact(\cF)} \setminus \{\emptyset\}$. The endpoints $p = 0$ (take $\cG = \cF$) and $p = 1$ (take $\cG = \emptyset$ if $\cF = \emptyset$, while $\Prb = 0$ if $\cF \neq \emptyset$) are immediate. For $p \in (0, 1)$, setting $q := p / K_{\mathrm{poly}}(N, r)$ and choosing $\cG \subseteq 2^{\Vact(\cF)} \setminus \{\emptyset\}$ with $w_q(\cG) = \tau_q(\cF)$ gives, by Theorem~(thm:main-cover),
\[
  M_p(\cF) \;\ge\; \frac{2}{3}\,K_{\mathrm{poly}}(N, r)\,w_{p / K_{\mathrm{poly}}(N, r)}(\cG) \;\ge\; w_{p / K_{\mathrm{poly}}(N, r)}(\cG),
\]
since $\frac{2}{3} C_0 (\ln 2)^2 > 1$. When $K(N, r) = 2r < K_{\mathrm{poly}}(N, r)$, restricting to $\Vact(\cF)$ (the case $|\Vact(\cF)| \le 1$ is immediate since $\tau_{p/(2r)}(\{\{v_0\}\}) \le \frac{p}{2} < -\ln(1 - p)$) and applying Lemma~(lem:small-edge)(3) at $\rho = p$ and $r_0 = \min(r, N) \le r$ yields $M_p(\cF) \ge \tau_{p/(2r_0)}(\cF) \ge \tau_{p/(2r)}(\cF) = w_{p/(2r)}(\cG)$, establishing~(eq:cs71-bound).

### Sharpness and separation benchmarks

Three concrete hypergraph families calibrate Theorem~(thm:main-cover) and Corollary~(cor:spread-cs71) and show why working with integral covers $\tau_{q_0}$ strictly improves on fractional covers $\tau_{q_0}^*$:

- *$W$ disjoint copies of perfect matchings $W \cdot \cF_{\mathrm{PM*}(m)$ ($r = m$, $q_0 = ((2m - 1)!!)^{-1/m} \sim \frac{e}{2m}$).} The uniform measure on the $W (2m - 1)!!$ copy-matchings is $(q_0, W)$-spread with $W = \tau_{q_0}^* = \tau_{q_0}$, and isolating vertex $1$ in each copy shows $\frac{2}{3}\frac{p}{q_0}W \le M_p(W\cdot \cF_{\mathrm{PM}}(m)) \le e(1 + o(1))\frac{p}{q_0} W$ for $p \ll 1$, sharp up to $\frac{3e}{2}$ across all $W \ge 1$. By contrast, Bell's optimal-rate Park--Pham bound~\cite{Bel23} recovers only $(2W)^{1/m}$ in place of $W$, and Campos and Cheng~\cite[Theorem~1.2]{CC26} require $\delta = \frac{W}{4 q_0 N} \sim \frac{1}{4 e m} < q_0$, violating $q_0 < \delta$.

- *Complete multipartite hypergraph $T(a, b)$ ($N = a b$, $r = a$).* The uniform measure is $(q_0, W)$-spread with $W = \tau_{q_0}^* = \tau_{q_0} = \min(q_0 b, (q_0 b)^a)$; for $q_0 b \ge 1$ and $p \ge K q_0$ ($K \gg \ln a$, $p \ll 1$), $M_p(T(a, b)) = (1 + o(1))\frac{p}{q_0} W$, whereas $p b = \ln a$ certifies the necessity of $K = \Omega(\ln r)$ in Question~7.1.

- *Complete $k$-graph $K_M^{(k)* = \binom{[M]}{k}$ at $q_0 M = 3k$ ($1 \le k < M/3$).} The uniform measure is $(q_0, 3)$-spread and $y_{\{v\}} \equiv 1/k$ gives $\tau_{q_0}^*(K_M^{(k)}) = 3$ identically. Yet Harris's inequality and Chernoff on $X \sim \mathrm{Bin}(M, q_0)$ ($\Prb(X \le k) \le 3^k \Ex[3^{-X}] \le e^{-(2 - \ln 3)k}$) yield
\[
  (1 - q_0)(2 - \ln 3)\,k \;\le\; \tau_{q_0}(K_M^{(k)}) \;\le\; 2.5\,k + 0.5 + O(k^2/M),
\]
where the upper bound uses $M - \lfloor \frac{k - 1}{3k}M \rfloor$ singletons plus pairs inside $k - 1$ equitable cliques on the remaining vertices. Thus $\tau_{q_0}(K_M^{(k)}) = \Theta(k)$ matches $M_p(K_M^{(k)}) \sim 3k\frac{p}{q_0}$ up to an absolute constant while $\tau_{q_0}^*$ loses a factor of $\Theta(k)$, showing that the inequality $\tau_{q_0}^*(\cF) \le \tau_{q_0}(\cF)$ cannot be reversed at fixed $q_0$.

### Linear-in-\texorpdfstring{$K_*$
{K*} hypergraph containers}

Campos and Cheng~\cite[Theorem~1.1 and Appendix~A]{CC26} proved hypergraph container lemmas with fingerprint bounds $2^8(\log n)(\log r) q n / \delta$ and $8 r q n / \delta$ under the assumption $0 < q < \delta < 1/2$. Combining the hard-core container algorithm of Campos and Samotij~\cite[Theorem~B]{CS26} directly with Theorem~(thm:main-cover) cancels $-\ln(1 - K_* q)$ identically, sharpening the quadratic reduction of Campos and Samotij~\cite[Theorem~F]{CS26} from $2 K^2$ to $\frac{3}{2} K_*$, removing the $q < \delta < 1/2$ floor, and recording the sharper $|C \setminus S|$ split.

**Proposition (Linear-in-$K_*$ hypergraph containers).** 
Let $V$ be a finite set of size $|V| = n \ge 1$, let $\cH \subseteq 2^V \setminus \{\emptyset\}$ be an $r$-bounded hypergraph ($r \ge 1$), and set $N := \max(2, |\Vact(\cH)|)$ and $K_* := \min\bigl(30\,r,\; C_0(\ln N)^2 \ln(e r)\bigr)$. For every $q > 0$ and every $\delta \in (0, 1]$, there exist a family $\cS \subseteq 2^V$ and maps $g : \cI(\cH) \to \cS$ and $f : \cS \to 2^V$ such that:

- For every $I \in \cI(\cH)$, $g(I) \subseteq I \subseteq f(g(I))$.

- For every $S \in \cS$ with $C := f(S)$, $|S| \le \frac{3 K_* q n}{2\delta}$, and whenever $K_* q \le \frac{2}{3}\delta$ the sharper bound $|S| \le K_* q |C \setminus S| + \frac{3 K_* q}{2\delta}|V \setminus C|$ holds.

- For every $S \in \cS$ with $C := f(S)$, there exists a cover $\cG \subseteq 2^{C \setminus S} \setminus \{\emptyset\}$ of $\cH[C]$ satisfying $w_q(\cG) \le \delta q |C \setminus S| \le \delta q |C|$.

**Proof.** 
Set $p_{\mathrm{hc}} := K_* q > 0$ and $\delta_{\mathrm{hc}} := \frac{2}{3}\delta \in (0, 2/3]$. If $p_{\mathrm{hc}} > \delta_{\mathrm{hc}}$, then $\frac{3 K_* q}{2\delta} = \frac{p_{\mathrm{hc}}}{\delta_{\mathrm{hc}}} > 1$, so $g(I) := f(I) := I$ and $\cG := \emptyset$ satisfy~(a)--(c) trivially. Assume henceforth $0 < p_{\mathrm{hc}} \le \delta_{\mathrm{hc}} < 1$, and fix a linear order on $V$.

Given $I \in \cI(\cH)$, initialize $\cH_0 := \cH$ and $S_0 := \emptyset$. At step $i \ge 0$, if some vertex $v \in V \setminus S_i$ satisfies $\{v\} \notin \cH_i$ and $p_{\{v\}}^{\cH_i, p_{\mathrm{hc}}} < (1 - \delta_{\mathrm{hc}})p_{\mathrm{hc}}$, pick the least such $v_i$ and update
\[
  (S_{i+1}, \cH_{i+1}) \;:=\;
  \begin{cases}
    \bigl(S_i \cup \{v_i\},\; \cH_i \cup \{E \setminus \{v_i\} : v_i \in E \in \cH_i\}\bigr) & \text{if } v_i \in I, \\[2pt]
    \bigl(S_i,\; \cH_i \cup \{\{v_i\}\}\bigr) & \text{if } v_i \notin I.
  \end{cases}
\]
Upon termination at $J \le n$, output $S := S_J$ and $C := \{v \in V : \{v\} \notin \cH_J\}$.

By induction on $i$, $S_i \subseteq I \in \cI(\cH_i)$ and $R \in \cI(\cH_i)$ holds if and only if $S_i \cup R \in \cI(\cH_i)$; running the algorithm on $S$ traces the identical sequence of vertices and produces the same $(S, C)$, so $g(I) := S$ and $f(S) := C$ satisfy~(a).

Setting $P_i := \Prb(V_{p_{\mathrm{hc}}} \in \cI(\cH_i))$, every step with $v_i \notin I$ satisfies $P_{i+1} \le P_i$, while every step with $v_i \in I$ satisfies $p_{\mathrm{hc}} P_{i+1} = \Prb(v_i \in V_{p_{\mathrm{hc}}} \in \cI(\cH_i)) < (1 - \delta_{\mathrm{hc}})p_{\mathrm{hc}} P_i$. Hence $M_{p_{\mathrm{hc}}}(\cH_J) \ge |S|(-\ln(1 - \delta_{\mathrm{hc}}))$. At termination, $b_v(\cH_J, p_{\mathrm{hc}})$ equals $1$ on $V \setminus C$, $0$ on $S$, and at most $\delta_{\mathrm{hc}}$ on $C \setminus S$. By Lemma~(lem:hardcore)(3) and the monotonicity bound $\frac{-\ln(1 - p_{\mathrm{hc}})}{-\ln(1 - \delta_{\mathrm{hc}})} \le \frac{p_{\mathrm{hc}}}{\delta_{\mathrm{hc}}}$ (from $p_{\mathrm{hc}} \le \delta_{\mathrm{hc}}$),
\begin{equation}
  |S| \;\le\; \frac{p_{\mathrm{hc}}}{\delta_{\mathrm{hc}}}\bigl(|V \setminus C| + \delta_{\mathrm{hc}}|C \setminus S|\bigr) \;=\; \frac{3 K_* q}{2\delta}|V \setminus C| + K_* q |C \setminus S| \;\le\; \frac{3 K_* q n}{2\delta},
\end{equation}
proving~(b).

For~(c), put $C' := C \setminus S$ and $\cH_S := \{E \setminus S : E \in \cH[C]\} \subseteq \cH_J[C'] \subseteq 2^{C'} \setminus \{\emptyset\}$. Projecting $\mu_{p_{\mathrm{hc}}}^{\cH_J}$ onto $C'$ yields $\mu_{p_{\mathrm{hc}}}^{\cH_J[C']}$ with $b_v(\cH_J[C'], p_{\mathrm{hc}}) \le \delta_{\mathrm{hc}}$ on $C'$, so Lemma~(lem:hardcore)(3) gives
\begin{equation}
  M_{p_{\mathrm{hc}}}(\cH_S) \;\le\; \bigl(-\ln(1 - p_{\mathrm{hc}})\bigr)\,\delta_{\mathrm{hc}}\,|C'|.
\end{equation}
Applying Theorem~(thm:main-cover) to the $r$-bounded hypergraph $\cH_S$ (with at most $N$ active vertices and $p_{\mathrm{hc}} = K_* q$) gives $\frac{2(-\ln(1 - p_{\mathrm{hc}}))}{3q}\tau_q(\cH_S) \le M_{p_{\mathrm{hc}}}(\cH_S)$. Combining with~(eq:container-M) and cancelling $-\ln(1 - p_{\mathrm{hc}}) > 0$ yields $\tau_q(\cH_S) \le \frac{3}{2}\delta_{\mathrm{hc}} q |C'| = \delta q |C \setminus S|$, and any minimum-$q$-weight cover $\cG \subseteq 2^{C \setminus S} \setminus \{\emptyset\}$ of $\cH_S$ covers $\cH[C]$.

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
