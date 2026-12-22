import TetrationEnergy.Single.Axis.AxisInputs
import TetrationEnergy.Single.Certificates.CertGlue

/-! Two sample points for the positive lower slope on the e-axis.
The fixed-point evaluator is only needed for J at 0.6 and 1.6. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

open Cert

private theorem sample {x : ℝ} {v : RBox} {n : ℕ}
    (hx : v.Holds x) (ht : |x| ≤ 16)
    (hu : (n*10000000000 : ℤ) ≤ (glue paramsE v).jump.mid - (glue paramsE v).jump.rad) :
    (n:ℝ)/10000 ≤ J 1 x := by
  have hj := (glue_ok e paramsE_ok hx ht).2.2.1
  have he : (n:ℝ)*10000000000 ≤
      ((glue paramsE v).jump.mid:ℝ) - (glue paramsE v).jump.rad := by exact_mod_cast hu
  have hp := (abs_le.mp hj).1
  norm_num [N] at hp
  linarith only [he,hp]

private theorem first_exp : 1.993 ≤ exp (1.15*0.6) := by
  have ht : 1.4119 ≤ exp 0.345 := exp_lower (by norm_num) (by norm_num) (by norm_num [ePoly])
  rw [show (1.15:ℝ)*0.6 = 0.345+0.345 by norm_num,exp_add]
  exact le_trans (by norm_num) (mul_le_mul ht ht (by norm_num) (exp_pos _).le)

private theorem second_exp : 6.28 ≤ exp (1.15*1.6) := by
  have ht : 1.584 ≤ exp 0.46 := exp_lower (by norm_num) (by norm_num) (by norm_num [ePoly])
  rw [show (1.15:ℝ)*1.6 = (↑(4:ℕ) : ℝ)*0.46 by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 4)

theorem slope_e :
    0.331 ≤ (exp (1.15*0.6)-1)/(exp (1.15*0.6)+1) ∧
    0.725 ≤ (exp (1.15*1.6)-1)/(exp (1.15*1.6)+1) ∧
    0.0139 ≤ (0.331*J 1 0.6 + (0.725-0.331)*J 1 1.6)/(2*π) := by
  have ha := sample (x := 0.6) (v := ⟨60000000000000,0⟩) (n := 1529)
    (by norm_num [RBox.Holds,N]) (by norm_num) (by decide +kernel)
  have hb := sample (x := 1.6) (v := ⟨160000000000000,0⟩) (n := 941)
    (by norm_num [RBox.Holds,N]) (by norm_num) (by decide +kernel)
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [first_exp]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [second_exp]
  · rw [le_div_iff₀ (by positivity)]
    norm_num at ha hb
    linarith only [ha,hb,Box.pi.hi]

end TetrationEnergy.Single.Fixed.Axis

