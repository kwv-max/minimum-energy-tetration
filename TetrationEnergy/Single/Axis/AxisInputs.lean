import TetrationEnergy.Single.Welding.WeldInputs

/-! Scalar hypotheses and conclusions for the imaginary axis.
The height variable y runs downwards from 0 to 2π before translation.
Only the short segment above π needs the refined upper estimate. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

structure Profile (L A c : ℝ) (F : ℝ → ℝ) : Prop where
  continuous : ContinuousOn F (Icc 0 (2*π))
  mono : MonotoneOn F (Icc 0 (2*π))
  lower : ∀ y ∈ Icc 0 π, h₀ L + (y-π)/(2*π)*J L 0 ≤ F y
  upper_lower : ∀ y ∈ Icc π (2*π), h₀ L + c*(y-π) ≤ F y
  upper : ∀ y ∈ Icc π (π+0.8),
    F y ≤ h₀ L + A*(β L).arg + 0.00000001 + (y-π)/(2*π)*J L 0

structure Data (L : ℝ) (F : ℝ → ℝ) (h T d₀ κ s₁ : ℝ) : Prop where
  height : π+h ∈ Icc 0 (2*π)
  span : 2*T ∈ Icc 0 (π+h)
  top : (∫ y in (0:ℝ)..π+h, exp (-F y)) = π
  bottom : (∫ y in π+h..2*π, exp (-F y)) = π-θ L
  across : (∫ y in π+h-2*T..π+h, exp (-F y)) = 2*θ L
  half : (∫ y in π+h-T..π+h, exp (-F y)) = s₁-π
  derivative : d₀ = exp (F (π+h))
  kappa : κ = Y L*d₀/sin T

structure Bounds (h T d₀ κ s₁ hL hU TL TU dL dU κL sL sU : ℝ) : Prop where
  height : h ∈ Ioo hL hU
  span : T ∈ Ioo TL TU
  derivative : d₀ ∈ Icc dL dU
  kappa : κL < κ
  midpoint : s₁-2*π ∈ Ioo sL sU

end TetrationEnergy.Single.Fixed.Axis

