# Related work and an exact comparison

[Overview](../README.md) · [한국어 안내](../README.ko.md) · [Mathematical problem](../TetrationEnergy/Single/Problem.lean)

## The same comparison polynomial at base e

[William Paulsen (2016), pp. 86–87](https://doi.org/10.11568/kjm.2016.24.1.81) studies a truncation of Julia's equation. The Julia system and the direct truncation of Abel's equation in the same paper are different systems. [Enes Unal's preprint](https://doi.org/10.5281/zenodo.25332789) and [Lean repository](https://github.com/enesunal/finite-julia-tetration/tree/cb14abe0b41b1e7cfc0a9acbed90203185b2d4e2) address the convergence of the Julia polynomials to the normalized Kneser field on a complex neighborhood of the real interval. They also address reconstruction on compact real height intervals and failure of convergence throughout a larger disk.

The correspondence is exact. With $a=e$, the comparison polynomial of degree at most $k$ in [our argument](Welding.md) satisfies

```math
P_k(0)=1,\qquad P_k(e^z)-e^zP_k(z)=O(z^k).
```

Multiplication by $e^{-z}$ preserves the order of vanishing. This gives Unal's finite system with $n=k$. Both arguments use conformal welding and estimates in two charts. See the [other project's proof guide](https://github.com/enesunal/finite-julia-tetration/blob/cb14abe0b41b1e7cfc0a9acbed90203185b2d4e2/docs/proof-guide.md) and [our geometry appendix](WeldingGeometry.md). Convergence of this comparator at base $e$ is prior work.

Here $G_k$ minimizes the derivative energy over the full admissible Sobolev class. Its degree bound is $2k-1$. The comparator supplies the estimate

```math
\frac{\|G_k^{(k)}\|_{L^2(0,1)}}{k!}\le |[x^k]P_k|.
```

A separate estimate transfers the endpoint bounds to admissible functions with that energy control. Convergence of the polynomials $P_k$ alone does not give this transfer. See [the quantitative proof](WeldingRate.md) and [the interval theorem](../TetrationEnergy/Single/Range/Conclusion.lean).

## A difference visible at order three

Take $a=e$ and $k=3$. The endpoint constraints reduce to

```math
g(0)=g(1)=1,\quad g'(1)-g'(0)=1,\quad g''(1)-g''(0)=g'(0).
```

Write $q=g'''$ and $w(t)=2-t+t^2$. Integration by parts gives

```math
\int_0^1 wq\,dt=[wg''-w'g'+w''g]_0^1
=2g'(0)-g'(1)-g'(0)=-1.
```

Cauchy–Schwarz gives $E_3(g)\ge 1/\int_0^1w^2=30/101$. The second polynomial below satisfies the endpoint constraints and attains equality because $G_3'''=-30w/101$.

```math
\begin{aligned}
 P_3(x)&=\frac{11-6x+7x^2-x^3}{11},\\
 G_3(x)&=\frac{404-220x+257x^2-40x^3+5x^4-2x^5}{404},\\
 E_3(P_3)-E_3(G_3)&=\frac{36}{121}-\frac{30}{101}=\frac{6}{12221}>0.
\end{aligned}
```

Run `python -B checks/cubic.py` for an [exact rational check](../checks/cubic.py). This example explains the distinction at a finite order. It is separate from the Lean convergence proof.

## Other connections

| Topic | Earlier work | Question addressed here |
|---|---|---|
| Complex selection | [Kneser (1950)](https://doi.org/10.1515/crll.1950.187.56) constructs a real analytic solution. [Trappmann and Kouznetsov, Criterion 1 and Theorems 1 and 5](https://arxiv.org/pdf/1006.3981) relate uniqueness to a univalent Abel coordinate and covering by its translates. | Which solution does the real variational problem approach? See the [identification argument](WeldingLimit.md). The cited Theorem 5 by itself supplies no energy estimate. |
| Computation | [Paulsen and Cowgill (2017)](https://arch.astate.edu/scm-mathfac/9/) study complex uniqueness and numerical iteration. [vaca22/kneser](https://github.com/vaca22/kneser) provides a numerical evaluator and certificates. | The limit here is taken in the order of the derivative being minimized. |
| Real fixed points | [Kuczma (1980)](https://doi.org/10.4064/ap-38-1-95-100) studies regular fractional iteration of convex maps. [Kouznetsov and Trappmann (2010)](https://mizugadro.mydns.jp/PAPERS/2010sqrt2.pdf) distinguish regular branches at base $\sqrt 2$. [Trappmann and Kouznetsov (2012)](https://mizugadro.mydns.jp/PAPERS/2012e1eMcom2590.pdf) treat the critical base. | [Convergence below and at the threshold](General/RealFixed.md) and [a common error bound](../TetrationEnergy/Single/RealFixed/Uniform/Conclusion.lean) for the energy minimizers. |
| Real shape conditions | In 2007 the [Tetration Forum](https://tetrationforum.org/showthread.php?tid=48) discussed log-convexity of the first derivative and [its limitations as a uniqueness test](https://tetrationforum.org/printthread.php?tid=6). These are historical discussions. | [The exact threshold](../TetrationEnergy/Single/Above/Sharp.lean) for eventual convexity of $\log T'$ in a specified class of real solutions. This condition differs from convexity of $\log T$. |
| Variational interpolation | [Schoenberg (1964)](https://pmc.ncbi.nlm.nih.gov/articles/PMC300377/) is a classical reference for splines with an integrated squared derivative penalty. | Here the endpoint derivatives are linked by Julia's equation. Uniqueness also requires excluding freedom in the polynomial nullspace of the penalty. |
| Other Lean work | [O-minimality with Kneser's tetration](https://github.com/agerko1729/o-minimality/tree/main/papers/kneser) treats definability and identification of the function at base $e$. | The main statements in this repository concern minimizers, convergence rates and real shape selection. |

## Scope of the search

Reviewed 22 December 2026 UTC. The search covered indexed papers and preprints, arXiv, public GitHub projects and the Tetration Forum. Search terms included finite Julia systems, Abel truncation, Kneser welding, least energy, variational splines, convex fractional iteration and log-convex tetration derivatives. The comparison uses the published finite systems, public theorem statements and proof guides. This review does not establish priority, exhaust unpublished work or independently certify the external proof libraries.
