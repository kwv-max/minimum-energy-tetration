import TetrationEnergy.Single.Contour.ContourLogBounds
import TetrationEnergy.Single.Fixed.FixedSeam

/-!
# Strip constants

The corrected upper bounds on J(0) come from the exact seam derivative,
with the exponential polynomial already used for the fixed point. The
strip radius is bounded from below by the quadratic estimate on cosine.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
variable {L A P R S x q M b : ℝ}

private theorem J0_lt (h : Certificate L) (hg : x ≤ gmin L)
    (hx : 0 < x) (he : 1/x < exp q) : J L 0 < q := by
  rw [h.J_eq,h.g_deriv_zero,← log_inv,log_lt_iff_lt_exp (inv_pos.mpr (hx.trans_le hg))]
  exact (inv_anti₀ hx hg).trans_lt (by simpa using he)

theorem J0_two : J (log 2) 0 < 0.10576 := by
  have hg : Box (gmin (log 2)) 0.899642 0.899643 := by
    rw [gmin_eq two_bracket.root]
    apply (((two_bracket.theta.div Box.two).mul (Box.one.add two_bracket.cosine)).div
      two_bracket.sine).enclose <;> norm_num
  apply J0_lt Fixed.two hg.lo hg.pos
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/0.899642 < 1.111554)
    (exp_lower (by norm_num) (by norm_num) (by norm_num [ePoly]))

theorem J0_e : J 1 0 < 0.16684 := by
  have hg : Box (gmin 1) 0.846344 0.846345 := by
    rw [gmin_eq e_bracket.root]
    apply (((e_bracket.theta.div Box.two).mul (Box.one.add e_bracket.cosine)).div
      e_bracket.sine).enclose <;> norm_num
  apply J0_lt Fixed.e hg.lo hg.pos
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/0.846344 < 1.18156)
    (exp_lower (by norm_num) (by norm_num) (by norm_num [ePoly]))

theorem ratio_two : π / D (log 2) ≤ 0.60454 := by
  rw [div_le_iff₀ (D_pos Fixed.two),D]
  linarith only [Box.pi.lo,two_bracket.theta.hi]

theorem ratio_e : π / D 1 ≤ 0.63519 := by
  rw [div_le_iff₀ (D_pos Fixed.e),D]
  linarith only [Box.pi.lo,e_bracket.theta.hi]

private theorem conformal_lower (h : Certificate L) (hA : π / D L ≤ A)
    (hp : A * (θ L / 2) ≤ P) (hc : 0 ≤ 1-P^2/2) (hR : 0 ≤ R)
    (hr : R*A ≤ 2*(1-P^2/2)) (hS : 0 ≤ S) (hs : 1-(1-P^2/2)^2 ≤ S^2) :
    R ≤ radius L ∧ sin (tilt L) ≤ S := by
  have ht : tilt L ≤ P := by
    rw [show tilt L = π/D L * (θ L/2) by unfold tilt; ring]
    exact (mul_le_mul_of_nonneg_right hA (half_pos h.theta_mem.1).le).trans hp
  have hcos : 1-P^2/2 ≤ cos (tilt L) := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    gcongr
    exact (tilt_mem h).1.le
  constructor
  · rw [radius,div_mul_eq_mul_div,le_div_iff₀ pi_pos,← div_le_iff₀' (D_pos h),
      mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hA hR).trans
      (hr.trans (mul_le_mul_of_nonneg_left hcos zero_le_two))
  · refine le_of_sq_le_sq ?_ hS
    linarith only [hs, sin_sq_add_cos_sq (tilt L), pow_le_pow_left₀ hc hcos 2]

theorem conformal_two :
    3.129 ≤ radius (log 2) ∧ sin (tilt (log 2)) ≤ 0.325 := by
  apply conformal_lower Fixed.two ratio_two (P := 0.32841)
  · linarith only [two_bracket.theta.hi]
  all_goals norm_num

theorem conformal_e :
    2.864 ≤ radius 1 ∧ sin (tilt 1) ≤ 0.416 := by
  apply conformal_lower Fixed.e ratio_e (P := 0.42471)
  · linarith only [e_bracket.theta.hi]
  all_goals norm_num

private theorem exp_shift (hb : 0 < b) (hn : b^2 ≤ Complex.normSq (β L))
    (hM : 0 ≤ M) (he : exp q ≤ M*b) :
    exp (h₀ L + q) ≤ M := by
  rw [← Complex.sq_norm] at hn
  have hβ : b ≤ ‖β L‖ := le_of_sq_le_sq hn (norm_nonneg _)
  have hp := hb.trans_le hβ
  rw [exp_add,h₀,exp_neg,exp_log hp,inv_mul_eq_div,div_le_iff₀ hp]
  exact he.trans (mul_le_mul_of_nonneg_left hβ hM)

theorem exp_two : exp (h₀ (log 2) + 0.03636) ≤ 1.253 := by
  apply exp_shift (b := 0.82772) (by norm_num) (le_trans (by norm_num) two_norm.lo) (by norm_num)
  exact exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])

theorem exp_e : exp (h₀ 1 + 0.06451) ≤ 1.353 := by
  apply exp_shift (b := 0.78879) (by norm_num) (le_trans (by norm_num) e_norm.lo) (by norm_num)
  exact exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])

end TetrationEnergy.Single.Contour
