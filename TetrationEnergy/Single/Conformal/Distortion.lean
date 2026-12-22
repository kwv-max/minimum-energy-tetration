import TetrationEnergy.Single.Conformal.DistortionNormalize
import TetrationEnergy.Single.Conformal.DistortionModel

/-! A coarse, scale-invariant bound on F″/F′ for a locally regular
entire map that is injective on a disk. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit

theorem disk_distortion {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hn : ∀ z, deriv F z ≠ 0) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hi : Set.InjOn F (Metric.ball x r)) :
    ‖deriv (deriv F) x / deriv F x‖ * r ≤ (10:ℝ)^16 := by
  by_contra! hb
  obtain ⟨f,H,hd,h₀,h₁,he,hH,hf'⟩ := disk_normalization hf hn hr hi hb
  exact model_contradiction hd h₀ h₁ he hH hf'

end TetrationEnergy.Single.Orbit

