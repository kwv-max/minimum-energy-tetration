import TetrationEnergy.Single.Fixed.Branch.FixedGAxisBounds

/-! At height −1.77, one scalar test at zero real part suffices. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing
open scoped ComplexConjugate

namespace Gluing

def axis : ℂ := ((-1.77 : ℝ) : ℂ)*I

theorem axis_re : axis.re = 0 := by simp [axis]
theorem axis_im : axis.im = -1.77 := by simp [axis]
theorem axis_chart : Chart axis := strip_chart (by rw [axis_im];norm_num)

theorem axis_Pq : (Pq axis).re = 1/2 ∧ (Pq axis).im = -Real.tan 0.885/2 := by
  have hc := Real.cos_pos_of_mem_Ioo (x := 0.885)
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
  have hn : N axis = 4*Real.cos 0.885^2 := by
    rw [N_eq,axis_re,axis_im,Real.exp_zero,Real.cos_neg,
      show (1.77 : ℝ) = 2*0.885 by norm_num,Real.cos_two_mul]
    ring
  constructor
  · have he := congrArg Complex.re (pq_sum axis_chart.ne)
    rw [add_re,one_re,Qq_re,hn,axis_re,axis_im,Real.exp_zero,Real.cos_neg,
      show (1.77 : ℝ) = 2*0.885 by norm_num,Real.cos_two_mul] at he
    have hh : (1+1*(2*Real.cos 0.885^2-1))/(4*Real.cos 0.885^2) = 1/2 := by
      field_simp
      ring
    linarith only [he,hh]
  · rw [Pq_im axis_chart,hn,axis_re,axis_im,Real.exp_zero,Real.sin_neg,
      show (1.77 : ℝ) = 2*0.885 by norm_num,Real.sin_two_mul,Real.tan_eq_sin_div_cos]
    field_simp
    ring

private theorem ratio_lower {a : ℂ} (hr : 0 < a.re) (hi : a.im < 0) :
    (a / conj a).im < 0 := by
  have hp : 0 < normSq (conj a) := by
    rw [normSq_conj]
    exact normSq_pos.mpr (norm_pos_iff.mp (hr.trans_le (re_le_norm _)))
  rw [div_im,conj_re,conj_im,← sub_div]
  exact div_neg_of_neg_of_pos (by linarith only [mul_neg_of_neg_of_pos hi hr]) hp

theorem angular_ratio {w : ℂ} (hx : 0.54 ≤ w.re) (hu : w.re ≤ 0.669)
    (hq : 1.22*w.re ≤ -w.im) :
    (sin w / conj (sin w) * exp ((1.37 : ℝ)*I)).im < 0 := by
  let r := exp ((0.685 : ℝ)*I)
  have he : exp ((1.37 : ℝ)*I) = r / conj r := by
    unfold r
    rw [← exp_conj,← exp_sub]
    congr 1
    rw [map_mul,conj_ofReal,conj_I]
    norm_num
    ring
  rw [he,div_mul_div_comm,← map_mul]
  have hq' := angular_gap hx hu hq
  rw [Real.cosh_neg,Real.sinh_neg] at hq'
  have hp : 0 < w.re := by linarith only [hx]
  have hn : w.im < 0 := by linarith only [hp,hq]
  have hc := Real.cos_pos_of_mem_Ioo (x := w.re)
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])
  have hc' := Real.cos_pos_of_mem_Ioo (x := 0.685)
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
  have hs' := Real.sin_pos_of_pos_of_lt_pi (x := 0.685) (by norm_num)
    (by linarith [Real.pi_gt_three])
  apply ratio_lower
  · rw [mul_re,(sin_parts w).1,(sin_parts w).2]
    unfold r
    rw [exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc
      (Real.sinh_neg_iff.mpr hn)) hs').trans (mul_pos (mul_pos hs (Real.cosh_pos _)) hc'))
  · rw [mul_im,(sin_parts w).1,(sin_parts w).2]
    unfold r
    rw [exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
    linarith only [hq']

end Gluing

theorem Certificate.G_axis {L : ℝ} (h : Certificate L) : (G L axis).im < -1.37 := by
  have hx : (X L axis).re = θ L/2 := by
    rw [X,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,axis_Pq.1]
    ring
  have hq : 1.22*(X L axis).re ≤ -(X L axis).im := by
    rw [hx,X,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,axis_Pq.2]
    linarith only [mul_lt_mul_of_pos_left axis_tangent h.root.angle.1]
  have hy : Yc L axis = conj (X L axis) := by
    have hr := congrArg Complex.re (XY_sum axis_chart L)
    rw [add_re,ofReal_re] at hr
    apply Complex.ext
    · rw [conj_re]; linarith only [hx,hr]
    · rw [conj_im,XY_im axis_chart]
  have hi : (exp (G L axis + (1.37 : ℝ)*I)).im < 0 := by
    rw [exp_add,h.exp_G axis_chart,hy,sin_conj]
    exact angular_ratio (by linarith only [hx,h.theta.1]) (by linarith only [hx,h.theta.2]) hq
  rw [exp_im,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,add_zero,mul_one] at hi
  have hn := (h.G_upper_half (z := -axis) (by rw [neg_im,axis_im];norm_num)
    (by rw [neg_im,axis_im];norm_num)).1
  rw [G_odd,neg_im] at hn
  by_contra! hb
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := (G L axis).im+1.37)
    (by linarith only [hb]) (by linarith only [hn,Real.pi_gt_three])
  exact hi.not_ge (mul_nonneg (Real.exp_pos _).le hs)

end TetrationEnergy.Single.Fixed
