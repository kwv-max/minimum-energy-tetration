import TetrationEnergy.Single.RealFixed.Interpolation.Bend

/-! Taking logarithms of adjacent lengths removes their common first-order scale. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {x y z L : ℝ}

theorem bend_mono (hx : 0 < x) (hxy : x ≤ y) : bend x ≤ bend y := by
  have hp (t : ℝ) (ht : 0 < t) : sinh t ≤ cosh t*t := by
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope sinh ht continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh,sinh_zero,sub_zero,sub_zero] at he
    exact (div_le_iff₀ ht).mp (he.symm.trans_le (cosh_le_cosh.mpr
      (by rw [abs_of_pos hc.1,abs_of_pos ht]; exact hc.2.le)))
  have hm : MonotoneOn (fun t => sinh t / t) (Ioi (0:ℝ)) := by
    have hd (t : ℝ) (ht : 0 < t) := (hasDerivAt_sinh t).div (hasDerivAt_id' t) ht.ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hu : 0 < t := interior_subset ht
    rw [(hd t hu).deriv,mul_one]
    exact div_nonneg (sub_nonneg.mpr (hp t hu)) (sq_nonneg _)
  exact log_le_log (div_pos (sinh_pos_iff.mpr (half_pos hx)) (half_pos hx))
    (hm (half_pos hx) (half_pos (hx.trans_le hxy)) (by linarith))

theorem log_increment (hL : 0 < L) (hxy : x < y) :
    log (step L y-step L x) =
      log (y-x) + log L + L*(x+y)/2 + bend (L*(y-x)) := by
  have hh := half_pos (mul_pos hL (sub_pos.mpr hxy))
  have hp := div_pos (sinh_pos_iff.mpr hh) hh
  have he : step L y-step L x = (y-x) * L * exp (L*(x+y)/2) *
      (sinh (L*(y-x)/2)/(L*(y-x)/2)) := by
    rw [sinh_eq]
    have ha : exp (L*(x+y)/2)*exp (L*(y-x)/2) = step L y := by
      rw [← exp_add,show L*(x+y)/2+L*(y-x)/2=L*y by ring]; rfl
    have hb : exp (L*(x+y)/2)*exp (-(L*(y-x)/2)) = step L x := by
      rw [← exp_add,show L*(x+y)/2+-(L*(y-x)/2)=L*x by ring]; rfl
    rw [← ha,← hb]
    rw [← mul_div_assoc,eq_div_iff hh.ne']
    ring
  rw [he,log_mul (by positivity) hp.ne',log_mul (by positivity) (exp_pos _).ne',
    log_mul (sub_pos.mpr hxy).ne' hL.ne',log_exp,bend]

def odds (x y z : ℝ) := log (y-x) - log (z-y)

theorem odds_step (hL : 0 < L) (hxy : x < y) (hyz : y < z) :
    odds (step L x) (step L y) (step L z) =
    odds x y z - L*(z-x)/2 + (bend (L*(y-x))-bend (L*(z-y))) := by
  rw [odds,log_increment hL hxy,log_increment hL hyz,odds]
  ring

end TetrationEnergy.Single.RealFixed
