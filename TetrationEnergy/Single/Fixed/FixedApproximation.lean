import TetrationEnergy.Single.Fixed.FixedCoefficients
import TetrationEnergy.Single.Fixed.FixedConstants

/-! Analytic consequences of the calibrated polynomial bounds. The last
estimates are conditional only on a pointwise error in log coordinates.
They do not assume that the numerical residual has been certified. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real
open Complex (I)
open scoped ComplexConjugate

namespace Fit
variable {L r A : ℝ} {l : Pairs} {z w : ℂ}

theorem bound (h : Fit L l r A) (hz : ‖z‖ ≤ 1) :
    ‖B L l z - (C₀ L l : ℂ)‖ ≤ S L l := by
  rw [B, add_assoc, add_sub_cancel_left,S]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h.pos,norm_div,norm_pow,Complex.norm_ofNat]
  exact add_le_add (mul_le_of_le_one_right h.pos.le hz)
    (div_le_div_of_nonneg_right (Pairs.bounded l hz).1 (by norm_num))

theorem derivative_bound (h : Fit L l r A) (hz : ‖z‖ ≤ 1) :
    ‖deriv (B L l) z‖ < 0.16 := by
  have hd : HasDerivAt (B L l)
      ((C₁ L l : ℂ)*I + Pairs.dpoly l z / 10^11) z := by
    have hd := (((hasDerivAt_id' z).const_mul ((C₁ L l : ℂ)*I)).const_add
      (C₀ L l : ℂ)).fun_add ((Pairs.derivative l z).div_const ((10:ℂ)^11))
    exact hd.congr_deriv (by rw [mul_one])
  rw [hd.deriv]
  apply lt_of_le_of_lt _ h.derivative
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h.pos,norm_div,norm_pow,Complex.norm_ofNat]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (Pairs.bounded l hz).2 (by norm_num))

private theorem im_formula (L : ℝ) (l : Pairs) (z : ℂ) :
    (B L l z).im = C₁ L l * z.re + (Pairs.poly l z).im / 10^11 := by
  have he : Pairs.poly l z / (10:ℂ)^11 = Pairs.poly l z / (↑((10:ℝ)^11) : ℂ) := by
    push_cast
    rfl
  rw [B,he,Complex.add_im,Complex.div_ofReal_im]
  simp [Complex.mul_im,Complex.mul_re]

theorem right_half (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ z.re) :
    0 ≤ (B L l z).im := by
  have him := Pairs.imag_bound l hz
  rw [abs_of_nonneg hr] at him
  have hw : (Pairs.weight l : ℝ)/10^11 < C₁ L l := by
    have hd := h.dominant
    unfold M at hd
    linarith only [hd]
  have he := div_le_div_of_nonneg_right (neg_le_abs (Pairs.poly l z).im |>.trans him)
    (by norm_num : 0 ≤ (10:ℝ)^11)
  rw [im_formula]
  linarith only [he,mul_le_mul_of_nonneg_right hw.le hr]

theorem right_edge (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hr : 1/2 ≤ z.re) :
    0.007 < (B L l z).im := by
  have he := div_le_div_of_nonneg_right
    ((neg_le_abs (Pairs.poly l z).im).trans ((Complex.abs_im_le_norm _).trans
      (Pairs.bounded l hz).1)) (by norm_num : 0 ≤ (10:ℝ)^11)
  rw [im_formula]
  linarith only [he,mul_le_mul_of_nonneg_left hr h.pos.le,h.margin]

theorem log_bounds (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hw : ‖w - B L l z‖ ≤ 0.002) :
    0.119 < w.re ∧ w.re < 0.34 ∧ |w.im| < r := by
  have hdist : ‖w - (C₀ L l : ℂ)‖ < r := by
    have hd := dist_triangle w (B L l z) (C₀ L l : ℂ)
    simp only [dist_eq_norm] at hd
    apply hd.trans_lt
    exact (add_le_add hw (h.bound hz)).trans_lt (by linarith only [h.spread])
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hdist)
  have hi := (Complex.abs_im_le_norm _).trans_lt hdist
  simp only [Complex.sub_re,Complex.ofReal_re] at hr
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  exact ⟨by linarith only [h.lower,hr.1],by linarith only [h.upper,hr.2],hi⟩

private theorem cos_small {y : ℝ} (hy : |y| < 0.095) : 0.995 < cos y := by
  have hc := (abs_sub_le_iff.mp (cos_bound (hy.le.trans (by norm_num)))).2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  rw [sq_abs] at h2
  linarith only [hc,h2,pow_le_pow_left₀ (abs_nonneg _) hy.le 4]

theorem exp_bounds (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hw : ‖w - B L l z‖ ≤ 0.002) :
    1.12 < (Complex.exp w).re ∧ ‖Complex.exp w‖ < 1.41 ∧
    |tan (Complex.exp w).arg| < A := by
  obtain ⟨hl,hu,hi⟩ := h.log_bounds hz hw
  have hc := cos_small (hi.trans_le h.angle)
  have hc' : 0 < cos w.im := lt_trans (by norm_num) hc
  have hel : (1.126 : ℝ) ≤ exp 0.119 :=
    exp_lower (by norm_num) (by norm_num) (by norm_num [ePoly])
  have heu : exp 0.34 ≤ (1.406 : ℝ) :=
    exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])
  have he := exp_pos w.re
  rw [Complex.tan_arg,Complex.exp_im,Complex.exp_re,Complex.norm_exp,
    mul_div_mul_left _ _ he.ne',abs_div,abs_of_pos hc',div_lt_iff₀ hc']
  refine ⟨?_, (exp_lt_exp.mpr hu).trans_le (heu.trans (by norm_num)),?_⟩
  · exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul (hel.trans (exp_le_exp.mpr hl.le)) hc.le (by norm_num) he.le)
  · exact (abs_sin_le_abs.trans_lt hi).trans
      (h.slope.trans_le (mul_le_mul_of_nonneg_left hc.le h.slope_pos.le))

theorem exp_error (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hw : ‖w - B L l z‖ ≤ 0.002) :
    ‖Complex.exp w - Complex.exp (B L l z)‖ < 0.0029 := by
  have hx := (h.exp_bounds (w := B L l z) hz (by simp; norm_num)).2.1
  have he : ‖Complex.exp (w - B L l z) - 1‖ ≤ exp 0.002 - 1 := by
    have hb := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (w - B L l z) 1
    simp at hb
    exact hb.trans (sub_le_sub (exp_le_exp.mpr hw) le_rfl)
  have hid : Complex.exp w - Complex.exp (B L l z) =
      Complex.exp (B L l z) * (Complex.exp (w - B L l z) - 1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,add_sub_cancel]
  rw [hid,norm_mul]
  exact (mul_le_mul hx.le he (norm_nonneg _) (by norm_num)).trans_lt residual_error.2.1

theorem right_sign (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ z.re)
    (hw : ‖w - B L l z‖ ≤ 0.002) : -0.003 < (Complex.exp w).im := by
  have hi := (h.log_bounds (w := B L l z) hz (by simp; norm_num)).2.2
  have hs : 0 ≤ (Complex.exp (B L l z)).im := by
    rw [Complex.exp_im]
    exact mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi (h.right_half hz hr)
      (by linarith only [(abs_lt.mp hi).2,h.angle,pi_gt_three]))
  have he := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (h.exp_error hz hw))
  rw [Complex.sub_im] at he
  linarith only [hs,he.1]

theorem edge_sign (h : Fit L l r A) (hz : ‖z‖ ≤ 1) (hr : 1/2 ≤ z.re)
    (hw : ‖w - B L l z‖ ≤ 0.002) : 0 < (Complex.exp w).im := by
  have hi := (h.log_bounds hz hw).2.2
  have he := abs_le.mp ((Complex.abs_im_le_norm _).trans hw)
  rw [Complex.sub_im] at he
  rw [Complex.exp_im]
  exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi
    (by linarith only [he.1,h.right_edge hz hr])
    (by linarith only [(abs_lt.mp hi).2,h.angle,pi_gt_three]))

end Fit
end TetrationEnergy.Single.Fixed
