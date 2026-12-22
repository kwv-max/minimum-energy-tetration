import TetrationEnergy.Single.Fixed.Branch.FixedGIterates

/-! The working domain of the continued seam and its two transition maps. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

def region := {z : ℂ | |z.im| ≤ 2.43 ∨ 3 ≤ |z.re|}

theorem region_chart {z : ℂ} (hz : z ∈ region) : Chart z :=
  Or.elim hz strip_chart end_chart

end Gluing

namespace Certificate
variable {L : ℝ} {z w : ℂ}

theorem G_on (h : Certificate L) : AnalyticOnNhd ℂ (G L) region :=
  fun _ hz => h.G_analytic (region_chart hz)

theorem G_region (h : Certificate L) (hz : z ∈ region) :
    0.23 < (deriv (G L) z).re ∧ |(deriv (G L) z).im| < 1.8 ∧ |(G L z-z).re| < 0.7 := by
  rcases hz with hs|ht
  · exact h.G_wide hs
  · obtain ⟨hd,hr,hi⟩ := h.G_end_bounds ht
    exact ⟨by linarith only [hr],by linarith only [hi],
      (abs_re_le_norm _).trans_lt (hd.trans (by norm_num))⟩

theorem down_range (h : Certificate L) (hz : z-period ∈ region) :
    AnalyticAt ℂ (down L) z ∧ exp ((L : ℂ)*J₀ L z) = J₀ L (down L z) ∧
    0.23 < (deriv (down L) z).re ∧ |(deriv (down L) z).im| < 1.8 ∧
    |(down L z-z).re| < 0.7 := by
  have hc := region_chart hz
  have he : J₀ L z = J₀ L (z-period) := by
    simpa only [sub_add_cancel] using J₀_period L hc.ne
  have hg := h.G_analytic hc
  have h₁ : AnalyticAt ℂ (fun t : ℂ => t-period) z := analyticAt_id.sub analyticAt_const
  have h₂ : deriv (down L) z = deriv (G L) (z-period) :=
    (((hg.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).sub_const period)).add_const
      ((θ L : ℂ)*I)).congr_deriv (mul_one _)).deriv
  obtain ⟨hr,hi,hb⟩ := h.G_region hz
  refine ⟨?_,?_,by rwa [h₂],by rwa [h₂],?_⟩
  · exact (hg.comp (f := fun t : ℂ => t-period) h₁).add analyticAt_const
  · rw [he,h.G_seam hc,down]
  · rw [sub_re,sub_re,period_re,sub_zero] at hb
    rw [down,sub_re,add_re]
    simpa using hb

theorem down_tail (h : Certificate L) (hz : z-period ∈ region)
    (ht : 5.5 ≤ |(down L z).re|) : ‖(deriv (down L) z)⁻¹ - 1‖ < 0.021 := by
  have hb := (h.down_range hz).2.2.2.2
  rw [sub_re] at hb
  have hr : 4.8 ≤ |z.re| := by
    have hn := norm_le_norm_sub_add (down L z).re z.re
    simp only [Real.norm_eq_abs] at hn
    linarith only [ht,hn,hb]
  have hr' : 3 ≤ |z.re| := by linarith only [hr]
  rw [h.down_deriv (end_chart hr')]
  refine (h.G_inv_deriv_end hr').trans ?_
  rw [div_lt_iff₀ (by linarith only [exp_end48 hr] : 0 < 1 - 2*Real.exp (-|z.re|))]
  linarith only [exp_end48 hr]

theorem up_tail (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L)
    (ht : 5.5 ≤ |(up L w).re|) : ‖(deriv (up L) w)⁻¹ - 1‖ < 0.021 := by
  rw [up_re] at ht
  rw [h.up_deriv hw,h.GI_deriv hw,inv_inv]
  have hr := (show (4.8:ℝ) ≤ 5.5 by norm_num).trans ht
  exact (h.G_ends ((show (3:ℝ) ≤ 4.8 by norm_num).trans hr)).2.trans
    ((exp_end48 hr).trans (by norm_num))

end Certificate
end TetrationEnergy.Single.Fixed
