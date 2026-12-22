# Minimum-Energy Tetration

[한국어 안내](README.ko.md) · [Related work and exact example](docs/RelatedWork.md) · [Proof guide in Korean](docs/SingleLean.md) · [Lean audit](Verify.lean)

Can a real minimization problem pick out Kneser's tetration? **Yes, for every fixed real base from 2 through $e$.** The Lean proofs also cover a separate interval where a real fixed point exists. The remaining ranges have different levels of evidence.

For a visual guide, open [docs/explorer.html](docs/explorer.html) in a browser from a local copy of this repository. The Korean explorer works offline. GitHub displays the HTML source.

## The problem

Fix $a>1$, write $f(x)=a^x$, and take an integer $k\ge1$. Among real functions $g\in H^k(0,1)$ with $g(0)=1$, match the first $k$ endpoint data of Julia's equation and minimize

```math
 E_k(g)=\int_0^1 |g^{(k)}(x)|^2\,dx,\qquad
 D_-^j(g\circ f)(0)=D_+^j(f'g)(0)\quad(0\le j<k).
```

The one-sided derivatives use only values in $[0,1]$. For example, $g(1)=\log a$. The [unique minimizer on this interval](TetrationEnergy/Single/General/Results.lean) is a polynomial $G_k$ of degree at most $2k-1$. See [Trial, energyAt and Least](TetrationEnergy/Single/Problem.lean) for the precise definitions.

When $G_k>0$, invert the coordinate below on $[-1,0]$, then extend by $T_k(h+1)=a^{T_k(h)}$. This gives $T_k(0)=1$.

```math
 A_k(x)=-1+\frac{\displaystyle\int_0^x G_k(t)^{-1}\,dt}
                    {\displaystyle\int_0^1 G_k(t)^{-1}\,dt}.
```

**Connection with prior work.** At base $e$ the comparison polynomial of degree at most $k$ is exactly [Paulsen's finite Julia polynomial](https://doi.org/10.11568/kjm.2016.24.1.81), whose convergence is addressed in [Unal's preprint and Lean project](https://github.com/enesunal/finite-julia-tetration). The minimizer already differs at order three. Its energy is $30/101$, compared with $36/121$ for the cubic. [See the derivation and comparison of methods](docs/RelatedWork.md).

## What is proved

Let $a_c=e^{1/e}$ and let $a_1$ be the [upper cutoff of the manuscript argument](docs/General/TraceStrip.md), approximately $6.57\times10^{2729}$.

| Base | Limit of the reconstructed height function | Status for single-order convergence |
|---|---|---|
| $1<a\le a_c$ | Normalized solution approaching the first real fixed point | Lean · [real_fixed_interval](TetrationEnergy/Single/RealFixed/Conclusion.lean) |
| $a_c<a<2$ | Kneser solution | [Manuscript](docs/General/SmallAngle.md) |
| $2\le a\le e$ | Kneser solution | Lean · [single_order_interval](TetrationEnergy/Single/Range/Conclusion.lean) |
| $e<a<a_1$ | Kneser solution | [Manuscript and interval checks](docs/WeldingIntervals.md) |
| $a\ge a_1$ | Undetermined here | The bound used in the manuscript stops applying. Divergence remains unproved. |

- **Across $[2,e]$**, [minimumAt_uniform_interval](TetrationEnergy/Single/Range/Conclusion.lean) gives uniform convergence to $\alpha'(0)/\alpha'(x)$ on $[0,1]$, with $\alpha$ the normalized Kneser Abel coordinate. Heights converge on every compact subset of $(-2,\infty)$. The [bounds for fixed derivative orders](TetrationEnergy/Single/Range/Rate.lean) allow constants depending on the base. No convergence on the entire complex plane is asserted.
- **Up to $a_c$**, [uniform_minimum](TetrationEnergy/Single/RealFixed/Uniform/Conclusion.lean) gives a common $C/k$ error bound for the speed and height values over all these bases and all real heights above $-2$. Below $a_c$, the two fixed points $p<q$ give a [faster estimate](TetrationEnergy/Single/RealFixed/Geometric/Conclusion.lean) of order $k(p/q)^k$ at a fixed base.
- **A separate uniqueness test** asks when eventual convexity of $\log T'$ with positive derivative singles out one continuous, strictly increasing normalized real solution. [shape_iff](TetrationEnergy/Single/Above/Sharp.lean) gives exactly $1<a\le a_c$. Above it, [a continuum of solutions](TetrationEnergy/Single/Above/Conclusion.lean) satisfies even global strict convexity of $\log T'$. The [real analytic strengthening](docs/General/AboveConvex.md) is a manuscript argument.
- **The multi-order model** sums weighted derivative energies. Its [real minimum theorem](TetrationEnergy/Witness.lean) is formalized. Its [full convergence argument](docs/Convergence.md) still uses analytical steps outside Lean.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan). [Lean 4.32.0](lean-toolchain) and the [Mathlib revision](lakefile.toml) are pinned. Run from the project root with Python 3.10 or newer. Use `python3` if needed.

```sh
python -B checks/cubic.py
python -B ci/verify.py --cache --fresh
```

The first command uses exact fractions and needs no packages. The second checks import coverage, fetches the required Mathlib cache, builds the project, runs the axiom audit and replays declarations in a fresh environment. Allow time and disk space for Lean and Mathlib. For routine local checks with an existing build, use `python -B ci/verify.py`. The underlying Lean commands are `lake build`, `lake env lean Verify.lean` and `lake env leanchecker --fresh Verify`.

[Verify.lean](Verify.lean) checks imported project declarations against `propext`, `Classical.choice` and `Quot.sound`. Theorem hypotheses remain part of the statements. The verification script and [optional Actions template](ci/verify.yml) are separate from the proof. The template is inactive until placed in `.github/workflows/`.

[Optional numerical checks](checks/) use [these pinned packages](checks/requirements.txt). In a separate Python environment, run

```sh
python -m pip install -r checks/requirements.txt
python -B checks/height_interpolation.py
python -B checks/above_convex.py
```

This is a research release with AI-assisted proof development, programming and documentation. The Lean checks apply to formal statements. The mathematical interpretation, handwritten extensions and experiments are open to independent review.
