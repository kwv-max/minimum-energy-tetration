import TetrationEnergy.Single.Kneser.KneserFibers
import TetrationEnergy.Single.Conformal.Distortion
import TetrationEnergy.Single.Conformal.GraphBound

/-! A lift univalent on one closed period is a translation.
Local univalence gives a reciprocal distance estimate for F''/F'.
The graph bound removes the apparent singularity along the seam. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit.BandLift
open Set Filter Topology Complex Warp
open scoped Real

variable {b : ℝ → ℝ} {F : ℂ → ℂ} {z w : ℂ} (p : BandLift b F)

def ratio (F : ℂ → ℂ) (z : ℂ) := deriv (deriv F) z / deriv F z

include p

theorem ratio_diff : Differentiable ℂ (ratio F) :=
  p.diff.deriv.deriv.div p.diff.deriv p.derivative_ne

theorem ratio_shift (z) : ratio F (z + period) = ratio F z := by
  have hh := ((p.diff.deriv (z+period)).hasDerivAt.comp z
    ((hasDerivAt_id' z).add_const period))
  have he : deriv F ∘ (fun z => z + period) = deriv F := funext p.derivative_shift
  rw [he,mul_one] at hh
  rw [ratio,ratio,p.derivative_shift,hh.unique ((p.diff.deriv z).hasDerivAt)]

theorem radius_control (hz : z.im ∈ Ioo (b z.re) (b z.re + 2*π)) :
    ‖ratio F z‖ * min (z.im-b z.re) (b z.re+2*π-z.im) ≤ 2*10^16 := by
  let r := min (z.im-b z.re) (b z.re+2*π-z.im) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2))
  have hm : Metric.ball z r ⊆ closedBand b (upper b) := by
    intro w hw
    rw [Metric.mem_ball,dist_eq_norm] at hw
    have hi := abs_lt.mp ((abs_im_le_norm _).trans_lt hw)
    have ht := abs_lt.mp ((p.lip w.re z.re).trans_lt
      ((show |w.re-z.re| ≤ ‖w-z‖ by simpa using abs_re_le_norm (w-z)).trans_lt hw))
    rw [sub_im] at hi
    have h₁ : 2*r ≤ z.im-b z.re := by unfold r; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_left _ _
    have h₂ : 2*r ≤ b z.re+2*π-z.im := by unfold r; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _
    change w.im ∈ Icc _ (b w.re+2*π)
    constructor <;> linarith only [hi,ht,h₁,h₂]
  have he := disk_distortion p.diff p.derivative_ne hr (p.inj.mono hm)
  change ‖ratio F z‖ * r ≤ (10:ℝ)^16 at he
  unfold r at he
  linarith only [he]

theorem ratio_constant (z : ℂ) : ratio F z = ratio F 0 :=
  constant_of_graph_bound p.lip p.ratio_diff p.ratio_shift
    (by positivity : (0:ℝ) < 2*10^16) (fun _ hz => p.radius_control hz) z

theorem ratio_zero : ratio F 0 = 0 := by
  let c := ratio F 0
  let G := fun w => deriv F w - c * F w
  have hd : Differentiable ℂ G := p.diff.deriv.sub (p.diff.const_mul c)
  have he (z : ℂ) : deriv G z = 0 := by
    have hh : deriv (deriv F) z / deriv F z = c := p.ratio_constant z
    have hv := ((p.diff.deriv z).hasDerivAt.sub ((p.diff z).hasDerivAt.const_mul c)).deriv
    exact hv.trans (sub_eq_zero.mpr ((div_eq_iff (p.derivative_ne z)).mp hh))
  have hx := is_const_of_deriv_eq_zero hd he (0+period) 0
  unfold G at hx
  rw [p.derivative_shift,p.shift,mul_add] at hx
  exact (mul_eq_zero.mp (show c * period = 0 by linear_combination -hx)).resolve_right period_ne

theorem translation (z : ℂ) : F z = F 0 + z := by
  have he (w) : deriv (deriv F) w = 0 :=
    (div_eq_zero_iff.mp ((p.ratio_constant w).trans p.ratio_zero)).resolve_right
      (p.derivative_ne w)
  let H := fun w : ℂ => F w - deriv F 0 * w
  have hd : Differentiable ℂ H := p.diff.sub (differentiable_id.const_mul _)
  have hh (w) : deriv H w = 0 := by
    have hv := ((p.diff w).hasDerivAt.sub ((hasDerivAt_id' w).const_mul (deriv F 0))).deriv
    rw [mul_one,is_const_of_deriv_eq_zero p.diff.deriv he w 0,sub_self] at hv
    exact hv
  have hl (w : ℂ) : F w = F 0 + deriv F 0 * w := by
    have hv := is_const_of_deriv_eq_zero hd hh w 0
    simpa [H,sub_eq_iff_eq_add] using hv
  have hc := hl (0+period)
  rw [p.shift,zero_add,add_right_inj] at hc
  have ho : deriv F 0 = 1 := mul_right_cancel₀ period_ne (by rw [← hc,one_mul])
  rw [hl z,ho,one_mul]

end TetrationEnergy.Single.Orbit.BandLift
