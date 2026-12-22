import TetrationEnergy.Single.Axis.AxisIntegral

/-!
# A row of the common angular bounds

All entries are rational witnesses. The strip, axis, and pole estimates use
the same row. Only the first two numbers describe the angular interval.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof

structure Row where
  -- Angle, h₀, argument of β, jump, jump derivative
  t : ℝ
  T : ℝ
  l : ℝ
  h : ℝ
  ang : ℝ
  j : ℝ
  dj : ℝ
  -- Bounds for the two fixed point coordinates
  ml : ℝ
  mh : ℝ
  yl : ℝ
  yh : ℝ
  -- Two passes for the slope
  B0 : ℝ
  A0 : ℝ
  low0 : ℝ
  steep : ℝ
  B : ℝ
  A : ℝ
  low : ℝ
  high : ℝ
  -- Bounds on the pole line
  ar : ℝ
  br : ℝ
  ratio : ℝ
  q : ℝ
  M : ℝ
  om : ℝ
  tilt : ℝ
  radius : ℝ
  S : ℝ
  r : ℝ
  s : ℝ
  -- One-dimensional comparison
  hiA : ℝ
  rate : ℝ
  drift : ℝ
  hL : ℝ
  hU : ℝ
  TL : ℝ
  TU : ℝ
  dL : ℝ
  dU : ℝ
  floor : ℝ
  -- Upper bound for sin of the span
  smt : ℝ

def Row.axis (p : Row) : Fixed.Axis.Parameters :=
  ⟨p.l, p.hiA, p.rate, p.drift, p.hL, p.hU, p.TL, p.TU, p.dL, p.dU, p.floor⟩

end TetrationEnergy.Single.RangeProof
