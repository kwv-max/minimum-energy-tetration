import TetrationEnergy.Single.RealFixed.Shape.Pullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! An elementary sharp quadratic bound for the logarithm of sinh(x/2)/(x/2). -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {x y : ℝ}

def bend (x : ℝ) := log (sinh (x/2)/(x/2))

private theorem auxiliary_pos (hx : 0 ≤ x) :
    1 ≤ exp (x+x^2/6)*(1-x+x^2/3) := by
  let f := fun t : ℝ => exp (t+t^2/6)*(1-t+t^2/3)
  have hd (t : ℝ) : HasDerivAt f (exp (t+t^2/6)*(t^3/9)) t := by
    have h := hasDerivAt_id' t
    have he := ((h.add ((h.pow 2).div_const 6)).exp).mul
      ((h.const_sub 1).add ((h.pow 2).div_const 3))
    convert he using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.pow_apply]; ring)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hu : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]; positivity
  simpa [f] using hm (show (0:ℝ) ∈ Ici 0 by simp) hx hx

theorem sinh_upper (hx : 0 ≤ x) : sinh x ≤ x * exp (x^2/6) := by
  let g := fun t : ℝ => (t*exp (t^2/6)-sinh t)*exp (-t)
  have hd (t : ℝ) : HasDerivAt g
      ((exp (t+t^2/6)*(1-t+t^2/3)-1)*(exp (-t))^2) t := by
    have h := hasDerivAt_id' t
    have he := ((h.mul ((h.pow 2).div_const 6).exp).sub (hasDerivAt_sinh t)).mul h.neg.exp
    convert he using 1 <;> first | rfl | skip
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply]
    rw [exp_add,sinh_eq,cosh_eq,exp_neg]
    field_simp
    ring
  have hm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hu : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg (sub_nonneg.mpr (auxiliary_pos hu)) (sq_nonneg _)
  have hh := hm (show (0:ℝ) ∈ Ici 0 by simp) hx hx
  rw [show g 0 = 0 by simp [g]] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (exp_pos _))

theorem bend_range (hx : 0 < x) : 0 ≤ bend x ∧ bend x ≤ x^2/24 := by
  have ht := half_pos hx
  constructor
  · exact log_nonneg ((one_le_div ht).mpr (self_le_sinh_iff.mpr ht.le))
  · have hh : sinh (x/2)/(x/2) ≤ exp ((x/2)^2/6) := by
      rw [div_le_iff₀ ht,mul_comm]
      exact sinh_upper ht.le
    have h := log_le_log (div_pos (sinh_pos_iff.mpr ht) ht) hh
    rwa [log_exp,show (x/2)^2/6 = x^2/24 by ring] at h

end TetrationEnergy.Single.RealFixed
