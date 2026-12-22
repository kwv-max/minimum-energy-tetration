import TetrationEnergy.Single.Axis.AxisConstants
import TetrationEnergy.Single.Axis.AxisSlope

/-! The corrected axis estimates, with the two scalar inputs separated
from the analytic construction of the welding and inverse coordinates. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

variable {F : ℝ → ℝ} {h T d₀ κ s₁ : ℝ}

private theorem kappa_two (ht : T ∈ Ioo 1.294 1.319)
    (hd : d₀ ∈ Icc 1.208 1.226) : 1.948 < Y (log 2)*d₀/sin T := by
  have hp := sin_pos_of_pos_of_lt_pi (lt_trans (by norm_num) ht.1)
    (ht.2.trans (by linarith only [pi_gt_three]))
  have hc : sin T ≤ cos 0.25 := by
    rw [← cos_pi_div_two_sub]
    exact strictAntiOn_cos.antitoneOn
      ⟨by norm_num,by linarith only [pi_gt_three]⟩
      ⟨by linarith only [Box.pi.lo,ht.2],by linarith only [ht.1,pi_pos]⟩
      (by linarith only [Box.pi.lo,ht.2])
  have hu := (abs_le.mp (cos_bound (x := 0.25) (by norm_num))).2
  norm_num at hu
  have he := mul_le_mul two_Y.lo hd.1 (by norm_num) two_Y.positive.le
  rw [lt_div_iff₀ hp]
  linarith only [he,hu,hc]

private theorem kappa_e (ht : T ∈ Ioo 1.649 1.713)
    (hd : d₀ ∈ Icc 1.280 1.305) : 1.711 < Y 1*d₀/sin T := by
  have hp := sin_pos_of_pos_of_lt_pi (lt_trans (by norm_num) ht.1)
    (ht.2.trans (by linarith only [pi_gt_three]))
  have he := mul_le_mul e_Y.lo hd.1 (by norm_num) e_Y.positive.le
  rw [lt_div_iff₀ hp]
  linarith only [he,sin_le_one T]

theorem bounds_two (P : Profile (log 2) 0.060 0 F) (D : Data (log 2) F h T d₀ κ s₁) :
    Bounds h T d₀ κ s₁ 0.569 0.659 1.294 1.319 1.208 1.226 1.948 (-2.083) (-2.055) := by
  have H := control_two P
  have ht := D.span_bounds H valid_two
  have hd := D.derivative_bounds H valid_two
  refine ⟨D.height_bounds H valid_two,ht,hd,?_,?_⟩
  · rw [D.kappa]
    exact kappa_two ht hd
  · obtain ⟨hu,hv⟩ := D.midpoint_bounds H valid_two
    simp only [twoParams] at hu
    exact ⟨by linarith only [hu,two_bracket.theta.lo,Box.pi.hi],
      by linarith only [hv,two_bracket.theta.hi,Box.pi.lo]⟩

theorem bounds_e (P : Profile 1 0.098 0.0139 F) (D : Data 1 F h T d₀ κ s₁) :
    Bounds h T d₀ κ s₁ 0.706 0.792 1.649 1.713 1.280 1.305 1.711 (-1.873) (-1.804) := by
  have H := control_e P
  have ht := D.span_bounds H valid_e
  have hd := D.derivative_bounds H valid_e
  refine ⟨D.height_bounds H valid_e,ht,hd,?_,?_⟩
  · rw [D.kappa]
    exact kappa_e ht hd
  · obtain ⟨hu,hv⟩ := D.midpoint_bounds H valid_e
    simp only [eParams] at hu
    exact ⟨by linarith only [hu,e_bracket.theta.lo,Box.pi.hi],
      by linarith only [hv,e_bracket.theta.hi,Box.pi.lo]⟩

theorem cot_sign_e (P : Profile 1 0.098 0.0139 F) (D : Data 1 F h T d₀ κ s₁) :
    π/2 < T ∧ cos T / sin T < 0 := by
  have ht := (bounds_e P D).span
  have ha : π/2 < T := by linarith only [ht.1,Box.pi.hi]
  have hb : T < π := by linarith only [ht.2,pi_gt_three]
  have hp : 0 < T := pi_div_two_pos.trans ha
  have hc := strictAntiOn_cos ⟨pi_div_two_pos.le,half_le_self pi_pos.le⟩ ⟨hp.le,hb.le⟩ ha
  rw [cos_pi_div_two] at hc
  exact ⟨ha,div_neg_of_neg_of_pos hc (sin_pos_of_pos_of_lt_pi hp hb)⟩

end TetrationEnergy.Single.Fixed.Axis

