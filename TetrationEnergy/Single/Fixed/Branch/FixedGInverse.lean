import TetrationEnergy.Single.Fixed.Branch.FixedGImage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The inverse branch is analytic on the entire image of the open
strip, including a neighborhood of the closed input band of §4. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing
open scoped Topology

def GI (L : ℝ) := Function.invFunOn (G L) (band 2.43)

namespace Certificate
variable {L : ℝ} {z w : ℂ}

theorem GI_G (h : Certificate L) (hz : |z.im| ≤ 2.43) : GI L (G L z) = z :=
  h.G_injective.leftInvOn_invFunOn hz

theorem G_GI (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    G L (GI L w) = w ∧ |(GI L w).im| < θ L := by
  obtain ⟨z,⟨hz,he⟩,-⟩ := h.G_unique_preimage hw
  have hz' : |z.im| ≤ 2.43 := by linarith only [hz,h.theta.2]
  rw [← he,h.GI_G hz']
  exact ⟨rfl,hz⟩

theorem GI_at_image (h : Certificate L) (hz : |z.im| < 2.43) :
    AnalyticAt ℂ (GI L) (G L z) ∧ deriv (GI L) (G L z) = (deriv (G L) z)⁻¹ := by
  have hc := strip_chart hz.le
  have hG := h.G_analytic hc
  have he : GI L ∘ G L =ᶠ[𝓝 z] id := by
    filter_upwards [Complex.continuous_im.abs.continuousAt.eventually
      (gt_mem_nhds hz)] with t ht
    exact h.GI_G (le_of_lt ht)
  have hi : AnalyticAt ℂ (GI L) (G L z) :=
    (analyticAt_comp_iff_of_deriv_ne_zero hG (h.G_deriv_ne hc)).mp
      (analyticAt_id.congr he.symm)
  refine ⟨hi,(mul_eq_one_iff_eq_inv₀ (h.G_deriv_ne hc)).mp ?_⟩
  rw [← deriv_comp _ hi.differentiableAt hG.differentiableAt,he.deriv_eq,deriv_id]

theorem GI_analytic (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    AnalyticAt ℂ (GI L) w := by
  obtain ⟨he,hz⟩ := h.G_GI hw
  rw [← he]
  exact (h.GI_at_image (hz.trans (by linarith only [h.theta.2]))).1

theorem GI_deriv (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    deriv (GI L) w = (deriv (G L) (GI L w))⁻¹ := by
  obtain ⟨he,hz⟩ := h.G_GI hw
  have hd := (h.GI_at_image (hz.trans (by linarith only [h.theta.2]))).2
  rwa [he] at hd

theorem G_inv_deriv_end (h : Certificate L) (ht : 3 ≤ |z.re|) :
    ‖(deriv (G L) z)⁻¹-1‖ < 2*Real.exp (-|z.re|)/(1-2*Real.exp (-|z.re|)) := by
  have hh := (h.G_ends ht).2
  have hb := exp_end ht
  have hp : 0 < 1-2*Real.exp (-|z.re|) := by linarith only [hb]
  have hl : 1-2*Real.exp (-|z.re|) ≤ ‖deriv (G L) z‖ := by
    have hk := norm_le_norm_sub_add (1 : ℂ) (deriv (G L) z)
    rw [norm_one,norm_sub_rev] at hk
    linarith only [hh,hk]
  rw [← one_div,div_sub_one (h.G_deriv_ne (end_chart ht)),norm_div,norm_sub_rev]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hp hl).trans_lt
    (div_lt_div_of_pos_right hh hp)

theorem GI_bounds (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    |(GI L w-w).re| < 0.7 ∧ ‖deriv (GI L) w-1‖ < 0.36 := by
  obtain ⟨he,hz⟩ := h.G_GI hw
  have hs := hz.le.trans (show θ L ≤ 2.43 by linarith only [h.theta.2])
  constructor
  · have hh := (h.G_wide hs).2.2
    rw [he,← neg_sub (GI L w),neg_re,abs_neg] at hh
    exact hh
  · rw [h.GI_deriv hw]
    rcases le_total |(GI L w).re| 3 with ht|ht
    · exact disk_narrow (c₁_bound h) (U_narrow h hz.le) (h.G_reciprocal_bound hs ht)
    · refine (h.G_inv_deriv_end ht).trans ?_
      rw [div_lt_iff₀ (by linarith only [exp_end ht] :
        0 < 1 - 2*Real.exp (-|(GI L w).re|))]
      linarith only [exp_end ht]

theorem GI_seam (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    exp ((L : ℂ)*J₀ L (GI L w)) = J₀ L (w + (θ L : ℂ)*I) := by
  obtain ⟨he,hz⟩ := h.G_GI hw
  have hs := hz.le.trans (show θ L ≤ 2.43 by linarith only [h.theta.2])
  exact (h.G_seam (strip_chart hs)).trans (by rw [he])

end Certificate
end TetrationEnergy.Single.Fixed
