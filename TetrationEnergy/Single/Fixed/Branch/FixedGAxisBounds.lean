import TetrationEnergy.Single.Fixed.Branch.FixedGOrder

/-! Scalar inequalities at the top of the overlap region. They hold for
every θ in the common certificate interval. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Real

theorem trig_real {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2.1) :
    |cos x - (1-x^2/2+x^4/24-x^6/720+x^8/40320)| ≤ 2*x^9/362880 ∧
    |sin x - (x-x^3/6+x^5/120-x^7/5040)| ≤ 2*x^9/362880 := by
  have hh := trig9 (z := (x : ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact hu)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
    ← Complex.ofReal_sin,← Complex.ofReal_cos,
    show cos9 (x : ℂ) = (↑(1-x^2/2+x^4/24-x^6/720+x^8/40320 : ℝ) : ℂ) by
      unfold cos9; push_cast;rfl,
    show sin9 (x : ℂ) = (↑(x-x^3/6+x^5/120-x^7/5040 : ℝ) : ℂ) by
      unfold sin9; push_cast;rfl,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh

theorem axis_tangent : 1.22 < tan 0.885 := by
  have hh := trig_real (x := 0.885) (by norm_num) (by norm_num)
  rw [tan_eq_sin_div_cos,lt_div_iff₀ (cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩)]
  linarith only [(abs_le.mp hh.1).2,(abs_le.mp hh.2).1]

theorem target_tangent : tan 0.685 < 0.82 := by
  have hh := trig_real (x := 0.685) (by norm_num) (by norm_num)
  rw [tan_eq_sin_div_cos,div_lt_iff₀ (cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩)]
  linarith only [(abs_le.mp hh.1).1,(abs_le.mp hh.2).2]

theorem tangent_small {x : ℝ} (hx : 0 < x) (hu : x ≤ 0.669) : tan x ≤ 1.21*x := by
  have hh := trig_real hx.le (hu.trans (by norm_num))
  have hq := pow_nonneg hx.le 3
  have hs : sin x ≤ x - 0.16*x^3 := by
    linarith only [(abs_le.mp hh.2).2,hq,pow_nonneg hx.le 7,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hu 2) hq,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hu 6) hq]
  have hc : 1 - x^2/2 ≤ cos x := by
    have hp := pow_nonneg hx.le 4
    linarith only [(abs_le.mp hh.1).1,hp,pow_nonneg hx.le 8,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hu 2) hp,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hu 5) hp]
  rw [tan_eq_sin_div_cos,div_le_iff₀ (cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩)]
  linarith only [hs,mul_le_mul_of_nonneg_left hc hx.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hu 2) hx.le,hx]

private theorem exp163 : 5.1 ≤ exp 1.63 := by
  have hu : 1.37 ≤ exp 0.315 :=
    exp_lower (by norm_num) (by norm_num) (by norm_num [ePoly])
  rw [show (1.63:ℝ) = 1+(0.315+0.315) by norm_num,exp_add,exp_add]
  exact le_trans (by norm_num) (mul_le_mul exp_one_gt_d9.le
    (mul_le_mul hu hu (by norm_num) (exp_pos _).le) (by norm_num) (exp_pos _).le)

theorem tangent_hyperbolic {x q : ℝ} (hx : 0.54 ≤ x) (hu : x ≤ 0.669)
    (hq : 1.22*x ≤ q) : x < tanh q := by
  have hl : 5.1*(2.44*x-0.63) ≤ exp (q+q) := by
    have he : 2.44*x-0.63 ≤ exp (q+q-1.63) := by
      linarith only [add_one_le_exp (q+q-1.63),hq]
    exact (mul_le_mul exp163 he (by linarith only [hx]) (exp_pos _).le).trans_eq
      (by rw [← exp_add,add_sub_cancel])
  have hh : 1+x < (1-x)*exp (q+q) := by
    have hm := mul_le_mul_of_nonneg_left hl (by linarith only [hu] : 0 ≤ 1-x)
    linarith only [hm,hu,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]
  rw [Real.tanh_eq,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (exp_pos q).le
  rw [exp_add] at hh
  linarith only [hh,show exp q*exp (-q) = 1 by rw [← exp_add,add_neg_cancel,exp_zero],
    show x*(exp q*exp (-q)) = x by rw [← exp_add,add_neg_cancel,exp_zero,mul_one]]

theorem angular_gap {x q : ℝ} (hx : 0.54 ≤ x) (hu : x ≤ 0.669)
    (hq : 1.22*x ≤ q) :
    sin x * cosh q * sin 0.685 < cos x * sinh q * cos 0.685 := by
  have hp : 0 < x := by linarith only [hx]
  have ht : 0 < tan x := tan_pos_of_pos_of_lt_pi_div_two hp (by linarith [pi_gt_three])
  have he : tan x * tan 0.685 < tanh q := by
    have hk := mul_lt_mul_of_pos_left target_tangent ht
    linarith only [hk,tangent_small hp hu,hp,tangent_hyperbolic hx hu hq]
  have hc := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  have hc' := cos_pos_of_mem_Ioo (x := 0.685) ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos,tanh_eq_sinh_div_cosh,
    div_mul_div_comm,div_lt_div_iff₀ (mul_pos hc hc') (cosh_pos q)] at he
  linarith only [he]

end TetrationEnergy.Single.Fixed.Gluing
