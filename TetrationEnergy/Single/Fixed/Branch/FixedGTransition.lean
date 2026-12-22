import TetrationEnergy.Single.Fixed.Branch.FixedGInverse

/-! Exact one-step maps for continuing the inverse coordinate down and
up one period. The lower map uses the same branch at every step. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

def period : ℂ := 2 * Real.pi * I

def down (L : ℝ) (z : ℂ) := G L (z-period) + (θ L : ℂ)*I
def up (L : ℝ) (w : ℂ) := period + GI L (w-(θ L : ℂ)*I)

theorem period_re : period.re = 0 := by simp [period]

theorem G_period (L : ℝ) (z : ℂ) : G L (z+period) = G L z + period := by
  unfold G X Yc Pq Qq period
  rw [exp_add,exp_two_pi_mul_I,mul_one]
  ring

theorem down_eq (L : ℝ) (z : ℂ) :
    down L z = G L z + ((θ L : ℂ)*I-period) := by
  have he := G_period L (z-period)
  rw [sub_add_cancel] at he
  rw [down,he]
  ring

theorem down_re (L : ℝ) (z : ℂ) : (down L z).re = (G L z).re := by
  rw [down_eq,add_re,sub_re,period_re]
  simp

theorem up_re (L : ℝ) (z : ℂ) : (up L z).re = (GI L (z-(θ L : ℂ)*I)).re := by
  rw [up,add_re,period_re,zero_add]

theorem J₀_period (L : ℝ) {z : ℂ} (hn : 1 + exp z ≠ 0) :
    J₀ L (z+period) = J₀ L z := by
  have he : exp (z+period) = exp z := by rw [exp_add,period,exp_two_pi_mul_I,mul_one]
  rw [coordinate_eq _ (by rwa [he]),he,coordinate_eq _ hn]

end Gluing

namespace Certificate
variable {z w : ℂ} {L : ℝ}

theorem GI_strict_deriv (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    HasStrictDerivAt (GI L) (deriv (G L) (GI L w))⁻¹ w := by
  rw [← h.GI_deriv hw]
  exact (h.GI_analytic hw).hasStrictDerivAt

theorem down_up (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L) :
    down L (up L w) = w := by
  rw [down,up,add_sub_cancel_left,(h.G_GI hw).1,sub_add_cancel]

theorem up_down (h : Certificate L) (hz : |(z-period).im| ≤ 2.43) :
    up L (down L z) = z := by
  rw [up,down,add_sub_cancel_right,h.GI_G hz,add_sub_cancel]

theorem down_analytic (h : Certificate L) (hc : Chart z) :
    AnalyticAt ℂ (down L) z := by
  rw [show down L = fun x => G L x + ((θ L : ℂ)*I-period) by funext x;exact down_eq L x]
  exact (h.G_analytic hc).add analyticAt_const

theorem down_deriv (h : Certificate L) (hc : Chart z) :
    deriv (down L) z = deriv (G L) z := by
  rw [show down L = fun x => G L x + ((θ L : ℂ)*I-period) by funext x;exact down_eq L x]
  exact ((h.G_analytic hc).differentiableAt.hasDerivAt.add_const _).deriv

theorem down_seam (h : Certificate L) (hc : Chart z) :
    exp ((L : ℂ)*J₀ L z) = J₀ L (down L z) := by
  have hc' : Chart (z-period) := by
    have he : exp (z-period) = exp z := by rw [exp_sub,period,exp_two_pi_mul_I,div_one]
    exact ⟨by rw [he];exact hc.ne,by rw [Pq,he];exact hc.pnorm,
      by rw [Qq,he];exact hc.qnorm⟩
  have he := J₀_period L hc'.ne
  rw [sub_add_cancel] at he
  exact (congrArg (fun t => exp ((L : ℂ)*t)) he).trans (h.G_seam hc')

theorem up_analytic (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L) :
    AnalyticAt ℂ (up L) w := by
  let f := fun x : ℂ => x-(θ L : ℂ)*I
  have ha : AnalyticAt ℂ f w := analyticAt_id.sub analyticAt_const
  have hi : AnalyticAt ℂ (GI L) (f w) := h.GI_analytic hw
  exact analyticAt_const.add (hi.comp ha)

theorem up_deriv (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L) :
    deriv (up L) w = deriv (GI L) (w-(θ L : ℂ)*I) := by
  have hd := (h.GI_analytic hw).differentiableAt.hasDerivAt.comp w
    ((hasDerivAt_id' w).sub_const ((θ L : ℂ)*I))
  exact ((hd.const_add period).congr_deriv (mul_one _)).deriv

theorem up_seam (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L) :
    exp ((L : ℂ)*J₀ L (up L w)) = J₀ L w := by
  have hs := (h.G_GI hw).2
  have hc := strip_chart (hs.le.trans (show θ L ≤ 2.43 by linarith only [h.theta.2]))
  rw [up,add_comm period,J₀_period _ hc.ne,h.GI_seam hw,sub_add_cancel]

end Certificate
end TetrationEnergy.Single.Fixed
