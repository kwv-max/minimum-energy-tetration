import TetrationEnergy.Single.Sobolev
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Closed-interval jets of an integral-coordinate representative.
Differentiating the transported Taylor polynomial at its center keeps
the upper limit of integration fixed, including at the two endpoints. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {n j : ℕ} {x : ℝ}

private def kernelAt (n : ℕ) (v : H) (x z : ℝ) :=
  ∫ t in Icc (0:ℝ) x, (z-t)^n*v t

private theorem kernel_deriv (n : ℕ) (v : H) (hx : x ∈ Icc (0:ℝ) 1) (z : ℝ) :
    HasDerivAt (kernelAt (n+1) v x) (((n:ℝ)+1)*kernelAt n v x z) z := by
  let ν := volume.restrict (Icc (0:ℝ) x)
  have hv : Integrable v ν :=
    (show IntegrableOn v (Icc (0:ℝ) 1) volume from (Lp.memLp v).integrable
      (by norm_num)).mono_set (Icc_subset_Icc_right hx.2)
  have hi (m : ℕ) (w : ℝ) : Integrable (fun t => (w-t)^m*v t) ν := by
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
      (show IntegrableOn v (Icc 0 x) volume from hv)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).1
      (hI.continuousOn_mul (show ContinuousOn (fun t => (w-t)^m) (uIcc 0 x) by fun_prop))
  let K (w t : ℝ) := ((n:ℝ)+1)*((w-t)^n*v t)
  let B (t : ℝ) := ((n:ℝ)+1)*((‖z‖+2)^n*‖v t‖)
  have hb : Integrable B ν := (hv.norm.const_mul _).const_mul _
  have he : ∀ᵐ t ∂ν, ∀ w ∈ Metric.ball z 1, ‖K w t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro w hw
    have hw' : ‖w-z‖ < 1 := by rwa [← dist_eq_norm]
    have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2.trans hx.2
    have hw'' : ‖w-t‖ ≤ ‖z‖+2 := by
      linarith only [norm_sub_le w t,norm_le_norm_sub_add w z,hw',ht']
    unfold K B
    rw [norm_mul,norm_mul,norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    gcongr
  have hd : ∀ᵐ t ∂ν, ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun u => (u-t)^(n+1)*v t) (K w t) w := by
    refine Eventually.of_forall fun t w _ => ?_
    refine ((((hasDerivAt_id' w).sub_const t).pow (n+1)).mul_const (v t)).congr_deriv ?_
    simp [K,mul_assoc]
  have hu := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => (w-t)^(n+1)*v t) (F' := K)
    (Metric.ball_mem_nhds z zero_lt_one) (Eventually.of_forall fun w => (hi (n+1) w).1)
    (hi (n+1) z) ((hi n z).const_mul _).1 he hb hd
  refine hu.2.congr_deriv ?_
  exact integral_const_mul _ _

private theorem kernel_iterated (v : H) (hx : x ∈ Icc (0:ℝ) 1) (hj : j ≤ n) (z : ℝ) :
    iteratedDeriv j (kernelAt n v x) z =
      (n.descFactorial j : ℝ) * kernelAt (n-j) v x z := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he : deriv (kernelAt (n+1) v x) = fun y => ((n:ℝ)+1)*kernelAt n v x y :=
        funext fun y => (kernel_deriv n v hx y).deriv
      rw [iteratedDeriv_succ',he,iteratedDeriv_const_mul_field,ih (by omega),
        Nat.succ_descFactorial_succ,Nat.succ_sub_succ_eq_sub]
      push_cast
      ring

private theorem transported_error (d : Data n) (hx : x ∈ Icc (0:ℝ) 1) :
    (fun z => (d.raw.toSobolev.polynomial x z - d.left z) +
      d.coeff (Fin.last n)*(z-x)^(n+1)) =
      fun z => ((n:ℝ)+1)*kernelAt n d.tail x z := by
  funext z
  rw [d.raw.toSobolev.taylor z hx,Primal.toPrimal_toSobolev,raw_left,raw_remainder d z hx,
    Data.rem,intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc,kernelAt]
  ring

/-- The exact error formula for an arbitrary L² tail. In particular the
fixed-order bound uses (n+1)!/(n-j)!, without a smoothness requirement on
the density or an extension of the input function off the interval. -/
theorem jet_remainder_eq (d : Data n) (hx : x ∈ Icc (0:ℝ) 1) (hj : j ≤ n) :
    iteratedDerivWithin j d.raw.value (Icc 0 1) x - iteratedDeriv j d.left x =
      ((n+1).descFactorial (j+1):ℝ)*integralPart (n-j) d.tail x := by
  have he := congrArg (fun f : ℝ → ℝ => iteratedDeriv j f x) (transported_error d hx)
  rw [iteratedDeriv_fun_add (by unfold Sobolev.polynomial Data.left; fun_prop)
      (by fun_prop),
    iteratedDeriv_fun_sub (by unfold Sobolev.polynomial; fun_prop)
      (by unfold Data.left; fun_prop),
    d.raw.toSobolev.polynomial_deriv x hj,iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,kernel_iterated d.tail hx hj] at he
  have hw : iteratedDeriv j (fun t => (t-x)^(n+1)) x = 0 := by
    simp only [iteratedDeriv_comp_sub_const (f := fun t : ℝ => t^(n+1)),sub_self,
      iteratedDeriv_pow,zero_pow (by omega : n+1-j ≠ 0),mul_zero]
  rw [hw,mul_zero,add_zero] at he
  rw [d.raw.derivWithin_eq hj hx,he,Nat.succ_descFactorial_succ,integralPart,
    intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc,kernelAt]
  push_cast
  ring

theorem jet_remainder_le (d : Data n) (hx : x ∈ Icc (0:ℝ) 1) (hj : j ≤ n) :
    |iteratedDerivWithin j d.raw.value (Icc 0 1) x - iteratedDeriv j d.left x| ≤
      ((n+1).descFactorial (j+1):ℝ)*‖d.tail‖ := by
  rw [jet_remainder_eq d hx hj,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ((n+1).descFactorial (j+1) : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_integralPart_le (n-j) d.tail hx) (by positivity)

end TetrationEnergy.Single

