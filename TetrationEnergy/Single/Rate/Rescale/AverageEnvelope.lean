import TetrationEnergy.Single.Rate.Basic

/-!
# The scalar envelope for a tilted average

Reserve one power of the radial variable for the derivative of the
exponential cutoff. The remaining power is absorbed by half of the
decay exponent.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Real MeasureTheory
variable {D : ℂ} {p c C b k : ℝ}

def tiltedConstant (D : ℂ) (p c C : ℝ) : ℝ :=
  C * ((p-1)/(c/2))^(p-1) / (‖D‖ * (c/2))

theorem tiltedConstant_pos (hd : D ≠ 0) (hp : 1 < p) (hc : 0 < c) (hC : 0 < C) :
    0 < tiltedConstant D p c C := by
  have ha := sub_pos.mpr hp
  have hD := norm_pos_iff.mpr hd
  unfold tiltedConstant
  positivity

def endKernel (b x : ℝ) : ℝ := b * exp x * exp (-b * exp x)

theorem endKernel_cont (b : ℝ) : Continuous (endKernel b) := by
  unfold endKernel
  fun_prop

theorem endKernel_mass (hb : 0 < b) (x y : ℝ) :
    (∫ t in x..y, endKernel b t) ≤ 1 := by
  let g := fun t => -exp (-b * exp t)
  have hd (t : ℝ) : HasDerivAt g (endKernel b t) t := by
    have he := (((Real.hasDerivAt_exp t).const_mul (-b)).exp).neg
    exact he.congr_deriv (by unfold endKernel; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((endKernel_cont b).intervalIntegrable _ _)]
  have hx : exp (-b * exp x) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (exp_pos x).le)
  unfold g
  linarith only [hx,exp_pos (-b * exp y)]

theorem tilted_envelope (hd : D ≠ 0) (hp : 1 < p) (hc : 0 < c)
    (hC : 0 < C) (hk : 0 < k) (x : ℝ) :
    C * exp (p*x) * exp (-c*k*exp x) / ‖D‖ ≤
      tiltedConstant D p c C * k^(-p) * endKernel (c/2*k) x := by
  have hD := norm_pos_iff.mpr hd
  have ha := sub_pos.mpr hp
  have hb := half_pos hc
  have ht := mul_pos hk (exp_pos x)
  have hpow : (k*exp x)^(p-1) * (k*exp x) = k^p * exp (p*x) := by
    rw [← Real.rpow_add_one ht.ne',sub_add_cancel,Real.mul_rpow hk.le (exp_pos x).le,
      ← Real.exp_mul,mul_comm x]
  have he : exp (c/2*(k*exp x)) * exp (-c*k*exp x) = exp (-(c/2*k)*exp x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hk' := Real.rpow_pos_of_pos hk p
  rw [div_le_iff₀ hD,Real.rpow_neg hk.le]
  apply le_of_mul_le_mul_left _ hk'
  calc
    _ = C * ((k*exp x)^(p-1) * (k*exp x)) * exp (-c*k*exp x) := by rw [hpow]; ring
    _ ≤ C * ((((p-1)/(c/2))^(p-1) * exp (c/2*(k*exp x))) * (k*exp x)) *
        exp (-c*k*exp x) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Welding.exp_envelope ha hb ht.le) ht.le) hC.le)
        (exp_pos _).le
    _ = C * ((p-1)/(c/2))^(p-1) * (k*exp x) *
        (exp (c/2*(k*exp x)) * exp (-c*k*exp x)) := by ring
    _ = _ := by
      rw [he,tiltedConstant,endKernel]
      field_simp

end TetrationEnergy.Single.Rate
