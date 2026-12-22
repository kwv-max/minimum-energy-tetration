import TetrationEnergy.Single.General.Phase
import TetrationEnergy.Single.General.SincLower

/-! A strict upper bound for the vertical shift at every principal root. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

/-- Tangent lines for the squares of ℓ and t² reduce the estimate
to a quadratic form in t and π. -/
private theorem phase_quadratic {t y : ℝ} (hy : t^2/6 + t^4/180 ≤ y) :
    0 < 3*y^2 + 3*t^2 - 8*π*t + 4*π^2 := by
  have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (3.14:ℝ)) pi_gt_d2.le 2
  linarith only [hy,sq_nonneg (y - 4/3),sq_nonneg (t^2 - 13/2),
    sq_nonneg (221*t - 180*π),hp]

theorem phase_lt_pi {L : ℝ} (h : Root L (θ L)) : δ L < π := by
  have he : θ L ^ 2/6 + θ L ^ 4/180 ≤ ℓ L :=
    ell_lower_quartic h.angle.1 h.angle.2
  rw [phase_vertical h,div_lt_iff₀ (phase_norm_pos h),Complex.normSq_apply,beta_re,beta_im]
  have hp := pi_pos
  field_simp
  linarith only [phase_quadratic he]

end TetrationEnergy.Single.Fixed
