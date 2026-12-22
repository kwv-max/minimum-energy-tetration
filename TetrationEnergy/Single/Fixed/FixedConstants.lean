import TetrationEnergy.Single.Fixed.FixedIntegrals

/-! Scalar constants in the boundary operator and the propagation of a
residual bound to the strip. These are estimates on the displayed scalar
expressions, independent of the construction of the welding map. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

def linearTerm : ℝ := 1.35 * 0.76 / (4*π)
def realError : ℝ := linearTerm * sin 0.15 + tan 0.15 * 0.34 / (2*π)
def imagError : ℝ := linearTerm + π * 0.091 / (6*0.98)
def contraction : ℝ := linearTerm + 1.35 * 0.34 / (2*π*0.98)

theorem angle_bounds : 0.98 < cos 0.15 ∧ tan 0.15 < 0.152 := by
  have hc : 0.988 < cos 0.15 := by
    have h := (abs_sub_le_iff.mp (cos_bound (x := 0.15) (by norm_num))).2
    norm_num at h
    linarith only [h]
  refine ⟨lt_trans (by norm_num) hc,?_⟩
  rw [tan_eq_sin_div_cos, div_lt_iff₀ (lt_trans (by norm_num) hc)]
  linarith only [hc,sin_le (show (0:ℝ) ≤ 0.15 by norm_num)]

theorem linear_bound : 0 < linearTerm ∧ linearTerm < 0.0817 := by
  unfold linearTerm
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith only [pi_gt_d2])⟩

theorem real_error_bound : realError < 0.0206 := by
  have ha := mul_le_mul linear_bound.2.le (sin_le (show (0:ℝ) ≤ 0.15 by norm_num))
    (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])).le (by norm_num)
  have hb : tan 0.15 * 0.34 / (2*π) < 0.0083 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [angle_bounds.2,pi_gt_d2]
  unfold realError
  linarith only [ha,hb]

theorem imag_error_bound : imagError < 0.131 := by
  have hb : π * 0.091 / (6*0.98) < 0.0487 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [pi_lt_d4]
  unfold imagError
  linarith only [hb,linear_bound.2]

theorem contraction_bound : contraction < 0.16 := by
  have hb : (1.35:ℝ) * 0.34 / (2*π*0.98) < 0.0746 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_gt_d2]
  unfold contraction
  linarith only [hb,linear_bound.2]

theorem Certificate.operator_constants {L : ℝ} (h : Certificate L) :
    0.07 < h₀ L - realError - 0.17/2 ∧ h₀ L + realError < 0.261 ∧
    0.261 < log 1.35 ∧ imagError < 0.131 ∧ contraction < 0.16 ∧ 0.98 < cos 0.15 := by
  refine ⟨by linarith only [real_error_bound, h.height_constant.1],
    by linarith only [real_error_bound, h.height_constant.2], ?_,
    imag_error_bound, contraction_bound, angle_bounds.1⟩
  rw [lt_log_iff_exp_lt (by norm_num)]
  exact lt_of_le_of_lt (exp_upper (by norm_num) (by norm_num)
    (b := 1.30) (by norm_num [ePoly])) (by norm_num)

theorem residual_error :
    (0.5:ℝ)*0.0005 + 1.35*0.004/(4*π) + π*0.002/(6*0.98) < 0.002 ∧
    1.41*(exp 0.002-1) < 0.0029 ∧ 1.41*tan 0.002 < 0.003 := by
  have ha : (1.35:ℝ)*0.004/(4*π) < 0.00044 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith only [pi_gt_d2])
  have hb : π*0.002/(6*0.98) < 0.00108 :=
    (div_lt_iff₀ (by norm_num)).mpr (by linarith only [pi_lt_d4])
  have he : exp 0.002 ≤ 1.00201 := exp_upper (by norm_num) (by norm_num)
    (by norm_num [ePoly])
  have hc : 0.99 < cos 0.002 := by
    have h := (abs_sub_le_iff.mp (cos_bound (x := 0.002) (by norm_num))).2
    norm_num at h
    linarith only [h]
  refine ⟨by linarith only [ha,hb],by linarith only [he],?_⟩
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_lt_iff₀ (lt_trans (by norm_num) hc)]
  linarith only [hc,sin_le (show (0:ℝ) ≤ 0.002 by norm_num)]

theorem tail_shift_constants : π*3/1.48 - 2*π > 0.08 ∧ 2*π - π/1.07 > 3.3 ∧
    2 * exp (-5.5) < 0.01 := by
  have he : (2.718:ℝ)^5 ≤ exp 5 := by
    rw [show (5:ℝ) = (↑(5:ℕ) : ℝ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 5
  have hu : (200:ℝ) < exp 5.5 := by
    rw [show (5.5:ℝ) = 5 + 0.5 by norm_num, exp_add]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul he (add_one_le_exp _)
      (by norm_num) (exp_pos _).le)
  have hl : 2*π + 0.08 < π*3/1.48 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith only [pi_gt_d2]
  have hr : π/1.07 < 2*π - 3.3 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [pi_gt_d2]
  refine ⟨by linarith only [hl],by linarith only [hr],?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith only [hu]

theorem Certificate.identification_constants {L : ℝ} (h : Certificate L) :
    0.19 < ℓ L - 0.01 ∧ ℓ L + 0.01 < 0.33 ∧
    1 < θ L - 0.01 - 0.13*0.33 ∧ θ L + 0.01 + 0.13*0.33 < 1.4 ∧
    (1.4:ℝ)*1.043 < 1.5 := by
  exact ⟨by linarith only [h.ell.1], by linarith only [h.ell.2],
    by linarith only [h.theta.1], by linarith only [h.theta.2], by norm_num⟩

end TetrationEnergy.Single.Fixed
