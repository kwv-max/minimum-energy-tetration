import TetrationEnergy.Single.Rate.Basic

/-! Holomorphic expansion at the left end of the logarithmic strip.
The continuation across both edges only has to be given near this end. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set
open scoped Real

def EndExpansion (T ν : ℝ) (S : ℂ → ℂ) : Prop :=
  ∃ (J U : ℂ → ℂ) (R C : ℝ), AnalyticAt ℂ J (circleMap 0 1 T) ∧
    J (circleMap 0 1 T) = 0 ∧ 0 < C ∧
    AnalyticOnNhd ℂ U {z : ℂ | z.im ∈ Icc (-1) (π+1) ∧ z.re < R} ∧
    (∀ z ∈ Strip.closedStrip, z.re < R → U z = S (Strip.chi T z)) ∧
    (∀ z : ℂ, z.im ∈ Icc (-1) (π+1) → z.re < R →
      ‖U z - J (Strip.chi T z)‖ ≤ C * Real.exp (ν * z.re))

end TetrationEnergy.Single.Rate
