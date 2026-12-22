import TetrationEnergy.Single.Fixed.Branch.FixedGDisk

/-! Derivative bounds on both strips of the seam. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

theorem wide_inverse {D : ℂ} (hr : 0.56 < D.re) (hd : ‖D - 2‖ < 2) :
    0.23 < (D⁻¹).re ∧ ‖D⁻¹‖ < 1.8 := by
  have hp : 0.56 < ‖D‖ := hr.trans_le (re_le_norm D)
  have hp' : 0 < ‖D‖ := lt_trans (by norm_num) hp
  constructor
  · have hh := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [← normSq_eq_norm_sq,normSq_sub] at hh
    norm_num [mul_re] at hh
    rw [inv_re,lt_div_iff₀ (normSq_pos.mpr (norm_pos_iff.mp hp'))]
    linarith only [hh,hr]
  · rw [norm_inv,← one_div,div_lt_iff₀ hp']
    linarith only [hp]

theorem narrow_inverse {D : ℂ} (hd : ‖D - 1‖ < 0.36) :
    0.73 < (D⁻¹).re ∧ ‖D⁻¹-1‖ < 0.57 := by
  have hh := abs_lt.mp ((abs_re_le_norm _).trans_lt hd)
  rw [sub_re,one_re] at hh
  have hp : 0.64 < ‖D‖ := by linarith only [hh.1,re_le_norm D]
  have hp' : 0 < ‖D‖ := lt_trans (by norm_num) hp
  constructor
  · have hs := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [sub_one_sq,← normSq_eq_norm_sq] at hs
    rw [inv_re,lt_div_iff₀ (normSq_pos.mpr (norm_pos_iff.mp hp'))]
    linarith only [hs,hh.2]
  · rw [← one_div,div_sub_one (norm_pos_iff.mp hp'),norm_div,norm_sub_rev,div_lt_iff₀ hp']
    linarith only [hd,hp]

end Gluing

namespace Certificate
variable {z : ℂ} {L : ℝ}

theorem G_deriv_wide (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    0.23 < (deriv (G L) z).re ∧ ‖deriv (G L) z‖ < 1.8 := by
  rcases le_total |z.re| 3 with ht|ht
  · obtain ⟨hr,hd⟩ := disk_wide (c₁_bound h) (U_wide hs) (U_parabola hs)
      (h.G_reciprocal_bound hs ht)
    simpa only [inv_inv] using wide_inverse hr hd
  · have hb := norm_le_norm_sub_add (deriv (G L) z) 1
    rw [norm_one] at hb
    exact ⟨by linarith only [(h.G_end_bounds ht).2.1],by
      linarith only [hb,(h.G_ends ht).2,exp_end ht]⟩

theorem G_deriv_narrow (h : Certificate L) (hs : |z.im| ≤ θ L) :
    0.73 < (deriv (G L) z).re ∧ ‖deriv (G L) z - 1‖ < 0.57 := by
  rcases le_total |z.re| 3 with ht|ht
  · have hs' : |z.im| ≤ 2.43 := by linarith only [h.theta.2,hs]
    have hd := disk_narrow (c₁_bound h) (U_narrow h hs) (h.G_reciprocal_bound hs' ht)
    simpa only [inv_inv] using narrow_inverse hd
  · exact ⟨(h.G_end_bounds ht).2.1,by linarith only [(h.G_ends ht).2,exp_end ht]⟩

theorem G_narrow (h : Certificate L) (hs : |z.im| ≤ θ L) :
    0.73 < (deriv (G L) z).re ∧ |(deriv (G L) z).im| < 1 := by
  obtain ⟨hr,hd⟩ := h.G_deriv_narrow hs
  have hi := (abs_im_le_norm _).trans_lt hd
  rw [sub_im,one_im,sub_zero] at hi
  exact ⟨hr,hi.trans (by norm_num)⟩

end Certificate
end TetrationEnergy.Single.Fixed
