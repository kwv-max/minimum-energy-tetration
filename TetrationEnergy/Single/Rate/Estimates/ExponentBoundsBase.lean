import TetrationEnergy.Single.Fixed.FixedNumerics

/-! Tight real endpoint data for the rate exponent. The same certified
degree-eleven exponential polynomial as in the fixed point calculation
suffices for all the logarithms. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.ExponentBounds
open Real Set Fixed

private theorem log_two : Box (log 2) 0.69314718054 0.69314718058 := by
  have hs : Box (√2) 1.41421356237309 1.41421356237310 := by
    refine ⟨by norm_num,Real.le_sqrt_of_sq_le ?_,(Real.sqrt_le_iff).mpr ?_⟩ <;> norm_num
  have ht : Box (log (√2)) 0.34657359027 0.34657359029 := by
    apply hs.logBound <;> norm_num [ePoly]
  rw [Real.log_sqrt (by norm_num)] at ht
  exact ⟨by norm_num,by linarith only [ht.lo],by linarith only [ht.hi]⟩

theorem log_log_two :
    -0.36651292063 ≤ log (log 2) ∧ log (log 2) ≤ -0.36651292054 := by
  have ht : Box (log (1/log 2)) 0.36651292054 0.36651292063 := by
    apply (Box.one.div log_two).logBound <;> norm_num [ePoly]
  rw [one_div,Real.log_inv] at ht
  exact ⟨by linarith only [ht.hi],by linarith only [ht.lo]⟩

theorem left_two :
    Box (log (1.086461156 / sin 1.086461156)) 0.205110687957 0.205110688059 := by
  apply ((Box.point two_left.pos).div two_left.sine).logBound <;> norm_num [ePoly]

theorem left_e :
    Box (log (1.337235700 / sin 1.337235700)) 0.318131504429 0.318131504524 := by
  apply ((Box.point e_left.pos).div e_left.sine).logBound <;> norm_num [ePoly]

end TetrationEnergy.Single.Rate.ExponentBounds

