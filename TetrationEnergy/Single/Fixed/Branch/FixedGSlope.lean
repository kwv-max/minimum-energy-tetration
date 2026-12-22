import TetrationEnergy.Single.Fixed.Branch.FixedGDomain

/-! How transition derivatives act on the initial inverse derivative
`1/c`, where `c` is the derivative of the basic coordinate. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

private theorem sq_pos_of_re {z : ℂ} (hr : 0 < z.re) : 0 < normSq z :=
  normSq_pos.mpr (norm_pos_iff.mp (hr.trans_le (re_le_norm _)))

theorem ratio_positive {d c : ℂ} (hr : 0 < c.re) (hi : |c.im| ≤ 0.1*c.re)
    (hd : 0.1*|d.im| < d.re) : 0 < (d/c).re := by
  have hb := mul_le_mul_of_nonneg_left hi (abs_nonneg d.im)
  rw [← abs_mul] at hb
  rw [div_re,← add_div]
  refine div_pos ?_ (sq_pos_of_re hr)
  linarith only [mul_lt_mul_of_pos_right hd hr,hb,neg_le_abs (d.im*c.im)]

theorem tilt_inverse {d : ℂ} {k : ℝ} (hr : 0 < d.re) (hi : |d.im| < k*d.re) :
    |d⁻¹.im| < k*d⁻¹.re := by
  have hp := sq_pos_of_re hr
  rw [inv_im,inv_re,abs_div,abs_neg,abs_of_pos hp,← mul_div_assoc]
  exact div_lt_div_of_pos_right hi hp

/-- The derivative bounds of §4 after a transition. -/
def controlled (z : ℂ) : Prop :=
  0 < z.re ∧ 1.07 < z⁻¹.re ∧ z⁻¹.re < 1.48 ∧ |z.im| < 0.13*z.re

theorem transport {c d : ℂ} (hc : 1.12 ≤ c.re ∧ c.re ≤ 1.41)
    (hi : |c.im| ≤ 0.1*c.re) (hd : ‖d⁻¹-1‖ < 0.021) : controlled (d/c) := by
  have hp : 0 < c.re := lt_of_lt_of_le (by norm_num) hc.1
  have hn : ‖c‖ ≤ 1.1*c.re := by
    have hh := norm_le_abs_re_add_abs_im c
    rw [abs_of_pos hp] at hh
    linarith only [hh,hi]
  have hb : ‖c*d⁻¹-c‖ < 0.0231*c.re := by
    rw [← mul_sub_one,norm_mul]
    linarith only [mul_lt_mul_of_pos_left hd (hp.trans_le (re_le_norm _)),hn]
  have hre := abs_lt.mp ((abs_re_le_norm _).trans_lt hb)
  have him := abs_lt.mp ((abs_im_le_norm _).trans_lt hb)
  rw [sub_re] at hre
  rw [sub_im] at him
  have hr : 1.07 < (c*d⁻¹).re := by linarith only [hre.1,hc.1]
  have hk : 0 < (c*d⁻¹).re := lt_trans (by norm_num) hr
  have hu : |(c*d⁻¹).im| < 0.13*(c*d⁻¹).re := by
    rw [abs_lt]
    constructor <;> linarith only [him.1,him.2,hre.1,(abs_le.mp hi).1,(abs_le.mp hi).2,hp]
  rw [show d/c = (c*d⁻¹)⁻¹ by rw [mul_inv_rev,inv_inv,div_eq_mul_inv]]
  unfold controlled
  rw [inv_inv]
  exact ⟨by rw [inv_re];exact div_pos hk (sq_pos_of_re hk),hr,
    by linarith only [hre.2,hc.2],tilt_inverse hk hu⟩

end Gluing

namespace Certificate
variable {L : ℝ} {z w c : ℂ}

theorem down_positive (h : Certificate L) (hz : z-period ∈ region)
    (hr : 0 < c.re) (hi : |c.im| ≤ 0.1*c.re) : 0 < (deriv (down L) z/c).re := by
  obtain ⟨_,_,ha,hb,-⟩ := h.down_range hz
  exact ratio_positive hr hi (by linarith only [ha,hb])

theorem up_positive (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L)
    (hr : 0 < c.re) (hi : |c.im| ≤ 0.1*c.re) : 0 < (deriv (up L) w/c).re := by
  rw [h.up_deriv hw]
  have hb := (h.GI_bounds hw).2
  have ha := abs_lt.mp ((abs_re_le_norm _).trans_lt hb)
  have he := (abs_im_le_norm _).trans_lt hb
  rw [sub_re,one_re] at ha
  rw [sub_im,one_im,sub_zero] at he
  exact ratio_positive hr hi (by linarith only [ha.1,he])

theorem down_iterate_controlled (h : Certificate L) {x : ℝ} {n : ℕ} (hx : 8.5 ≤ x)
    (hz : x/1.41 ≤ |z.re|) (hn : (n : ℝ) ≤ steps x)
    (hc : 1.12 ≤ c.re ∧ c.re ≤ 1.41) (hi : |c.im| ≤ 0.1*c.re) :
    controlled (deriv ((down L)^[n]) z/c) :=
  transport hc hi (by linarith only [(h.down_iterate hx hz hn).2.2.2,weight_le hx])

theorem down_controlled (h : Certificate L) (hz : z-period ∈ region)
    (ht : 5.5 ≤ |(down L z).re|) (hc : 1.12 ≤ c.re ∧ c.re ≤ 1.41)
    (hi : |c.im| ≤ 0.1*c.re) : controlled (deriv (down L) z/c) :=
  transport hc hi (h.down_tail hz ht)

theorem up_controlled (h : Certificate L) (hw : |(w-(θ L : ℂ)*I).im| ≤ 0.73*θ L)
    (ht : 5.5 ≤ |(up L w).re|) (hc : 1.12 ≤ c.re ∧ c.re ≤ 1.41)
    (hi : |c.im| ≤ 0.1*c.re) : controlled (deriv (up L) w/c) :=
  transport hc hi (h.up_tail hw ht)

end Certificate
end TetrationEnergy.Single.Fixed
