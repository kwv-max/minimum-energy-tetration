import TetrationEnergy.Single.Axis.AxisMidpoint

/-! Rational parameters for the axis comparisons. All exponentials in
these inequalities have arguments between 0 and 0.6 after reciprocation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

def twoParams : Parameters :=
  ⟨0.189069, 0.191443, 0.016839, 0, 0.569, 0.659, 1.294, 1.319, 1.208, 1.226, 1.166⟩

def eParams : Parameters :=
  ⟨0.23724, 0.243563, 0.026563, 0.0139, 0.706, 0.792, 1.649, 1.713, 1.280, 1.305, 1.178⟩

variable {F : ℝ → ℝ}

theorem control_two (h : Profile (log 2) 0.060 0 F) : Control twoParams F := by
  refine Profile.control h inputs_two.height.1 ?_ ?_
  · simp only [twoParams]
    linarith only [inputs_two.height.2,inputs_two.angle]
  · simp only [twoParams]
    linarith only [inputs_two.jump,Box.pi.lo]

theorem control_e (h : Profile 1 0.098 0.0139 F) : Control eParams F := by
  refine Profile.control h inputs_e.height.1 ?_ ?_
  · simp only [eParams]
    linarith only [inputs_e.height.2,inputs_e.angle]
  · simp only [eParams]
    linarith only [inputs_e.jump,Box.pi.lo]

theorem valid_two : Valid (log 2) twoParams := by
  have hl : 1.208124 ≤ exp 0.189069 := by apply exp_lower <;> norm_num [ePoly]
  have hu : exp 0.191443 ≤ 1.210996 := by apply exp_upper <;> norm_num [ePoly]
  have ht : exp (0.016839*π) ≤ 1.054326 := by
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left Box.pi.hi (by norm_num :
      (0:ℝ) ≤ 0.016839))).trans
    apply exp_upper <;> norm_num [ePoly]
  have hw : exp (0.016839*(2*1.294-0.569)) ≤ 1.034583 := by
    apply exp_upper <;> norm_num [ePoly]
  constructor <;> simp only [twoParams]
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨by norm_num,by linarith only [Box.pi.lo]⟩
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by norm_num)]
    linarith only [ht,mul_le_mul hl Box.pi.lo (by norm_num) (exp_pos _).le]
  · have hd : 3.1415926535-1.086461159 ≤ π-θ (log 2) :=
      sub_le_sub Box.pi.lo two_bracket.theta.hi
    rw [bottomCap,if_pos rfl]
    linarith only [Box.pi.hi,mul_le_mul hl hd (by norm_num) (exp_pos _).le]
  · have he := mul_le_mul hl two_bracket.theta.lo (by norm_num) (exp_pos _).le
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by norm_num)]
    linarith only [hw,he]
  · have he := mul_le_mul hu two_bracket.theta.hi two.root.angle.1.le (by norm_num)
    linarith only [he]
  · apply exp_lower <;> norm_num [ePoly]
  · apply exp_upper <;> norm_num [ePoly]
  · apply exp_lower <;> norm_num [ePoly]

private theorem bottom_e : bottomCap 0.0139 0.792 ≤ 2.2864 := by
  have ha : 1.0110696 ≤ exp (0.0139*0.792) := by apply exp_lower <;> norm_num [ePoly]
  have hb : exp (0.0139*π) ≤ 1.0446357 := by
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left Box.pi.hi (by norm_num :
      (0:ℝ) ≤ 0.0139))).trans
    apply exp_upper <;> norm_num [ePoly]
  have h₁ : exp (-0.0139*0.792) ≤ 1/1.0110696 := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ha
  have h₂ : 1/1.0446357 ≤ exp (-0.0139*π) := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hb
  rw [bottomCap,if_neg (by norm_num),div_le_iff₀ (by norm_num)]
  linarith only [h₁,h₂]

theorem valid_e : Valid 1 eParams := by
  have hl : 1.267745 ≤ exp 0.23724 := by apply exp_lower <;> norm_num [ePoly]
  have hu : exp 0.243563 ≤ 1.275787 := by apply exp_upper <;> norm_num [ePoly]
  have ht : exp (0.026563*π) ≤ 1.087032 := by
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left Box.pi.hi (by norm_num :
      (0:ℝ) ≤ 0.026563))).trans
    apply exp_upper <;> norm_num [ePoly]
  have hw : exp (0.026563*(2*1.649-0.706)) ≤ 1.071277 := by
    apply exp_upper <;> norm_num [ePoly]
  constructor <;> simp only [eParams]
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨by norm_num,by linarith only [Box.pi.lo]⟩
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by norm_num)]
    linarith only [ht,mul_le_mul hl Box.pi.lo (by norm_num) (exp_pos _).le]
  · have hd : 3.1415926535-1.337235703 ≤ π-θ 1 := sub_le_sub Box.pi.lo e_bracket.theta.hi
    linarith only [bottom_e,mul_le_mul hl hd (by norm_num) (exp_pos _).le]
  · have he := mul_le_mul hl e_bracket.theta.lo (by norm_num) (exp_pos _).le
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by norm_num)]
    linarith only [hw,he]
  · have he := mul_le_mul hu e_bracket.theta.hi e.root.angle.1.le (by norm_num)
    linarith only [he]
  · apply exp_lower <;> norm_num [ePoly]
  · apply exp_upper <;> norm_num [ePoly]
  · apply exp_lower <;> norm_num [ePoly]

end TetrationEnergy.Single.Fixed.Axis

