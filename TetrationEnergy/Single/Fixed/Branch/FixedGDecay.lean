import TetrationEnergy.Single.Fixed.Branch.FixedGTransition

/-! Explicit decay of the product error in repeated continuation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Real Filter
open scoped Topology

def steps (x : ℝ) := 1.5 + 0.016*x
def radius (x : ℝ) := x/1.41 - 0.42*steps x
def weight (x : ℝ) := exp (-(0.3*(x-8.5)))

theorem radius_bound {x : ℝ} (hx : 8.5 ≤ x) : 5.3 + 0.69*(x-8.5) < radius x := by
  unfold radius steps
  rw [show (1.41:ℝ) = 141/100 by norm_num,div_div_eq_mul_div]
  linarith only [hx]

theorem weight_le {x : ℝ} (hx : 8.5 ≤ x) : weight x ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [hx])

theorem weight_pos (x : ℝ) : 0 < weight x := exp_pos _

theorem weight_tendsto : Tendsto weight atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => 0.3*(x-8.5)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (10*b/3 + 8.5)] with x hx
    linarith only [hx]
  exact tendsto_exp_neg_atTop_nhds_zero.comp ht

theorem exp48 : 100 < exp 4.8 := by
  rw [show (4.8:ℝ) = 3+1+(0.4+0.4) by norm_num,exp_add,exp_add,exp_add]
  have hu : 1.4 ≤ exp 0.4 := by linarith only [add_one_le_exp 0.4]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (mul_le_mul exp_three.1.le exp_one_gt_d9.le (by norm_num) (exp_pos _).le)
    (mul_le_mul hu hu (by norm_num) (exp_pos _).le) (by norm_num) (by positivity))

theorem exp53 : 190 < exp 5.3 := by
  rw [show (5.3:ℝ) = 3+(1+1)+0.3 by norm_num,exp_add,exp_add,exp_add]
  have hu : 1.3 ≤ exp 0.3 := by linarith only [add_one_le_exp 0.3]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (mul_le_mul exp_three.1.le (mul_le_mul exp_one_gt_d9.le exp_one_gt_d9.le
      (by norm_num) (exp_pos _).le) (by norm_num) (exp_pos _).le)
    hu (by norm_num) (by positivity))

theorem exp_end48 {x : ℝ} (hx : 4.8 ≤ x) : 2*exp (-x) < 0.02 := by
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [exp48,exp_le_exp.mpr hx]

theorem radius_decay {x : ℝ} (hx : 8.5 ≤ x) :
    steps x * (2*exp (-radius x)) < 0.018*weight x := by
  have hr : 5.3 + 0.39*(x-8.5) ≤ radius x + -(0.3*(x-8.5)) := by
    linarith only [radius_bound hx]
  have hb := exp_le_exp.mpr hr
  rw [exp_add,exp_add] at hb
  have hs := mul_le_mul exp53.le (add_one_le_exp (0.39*(x-8.5)))
    (by linarith only [hx]) (exp_pos _).le
  rw [exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_lt_iff₀ (exp_pos _),weight,steps]
  linarith only [hb,hs,hx]

private theorem exponential_error {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 0.018) :
    exp q - 1 ≤ 1.02*q := by
  have hh : exp q ≤ 1.02 := (exp_le_exp.mpr hb).trans
    (exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly]))
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-q)) (exp_pos q).le
  rw [← exp_add,add_neg_cancel,exp_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right hh hq]

theorem product_error {x : ℝ} (hx : 8.5 ≤ x) {n : ℕ} (hn : (n : ℝ) ≤ steps x) :
    exp (n * (2*exp (-radius x))) - 1 < 0.019*weight x := by
  have he := (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*exp (-radius x))).trans_lt
    (radius_decay hx)
  have hu : n * (2*exp (-radius x)) ≤ 0.018 := by linarith only [he,weight_le hx]
  exact (exponential_error (by positivity) hu).trans_lt (by linarith only [he,weight_pos x])

end TetrationEnergy.Single.Fixed.Gluing
