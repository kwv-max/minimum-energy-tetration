import TetrationEnergy.Single.Main
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! On polynomial densities the ordinary derivative recovers the integral
coordinate almost everywhere. This identifies the objective of the
minimizer with the literal integral of its squared kth derivative. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology MeasureTheory Jets
open scoped ContDiff
variable {n : ℕ}

def betaNat (n j : ℕ) : ℝ := ∫ t in (0:ℝ)..1, (1-t)^n*t^j

theorem beta_step (n j : ℕ) :
    betaNat (n+1) j * ((j:ℝ)+1) = ((n:ℝ)+1)*betaNat n (j+1) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := fun t => (1-t)^(n+1)) (v := fun t => t^(j+1))
    (u' := fun t => -((n:ℝ)+1)*(1-t)^n) (v' := fun t => ((j:ℝ)+1)*t^j)
    (by fun_prop) (by fun_prop)
    (fun t _ => by simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_neg,mul_one,neg_mul] using! (((hasDerivAt_id' t).const_sub 1).pow (n+1)))
    (fun t _ => by simpa using! (hasDerivAt_pow (j+1) t))
    ((show Continuous (fun t : ℝ => -((n:ℝ)+1)*(1-t)^n) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => ((j:ℝ)+1)*t^j) by fun_prop).intervalIntegrable _ _)
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,mul_zero,sub_zero,
    mul_left_comm ((1-_:ℝ)^(n+1)) ((j:ℝ)+1),mul_assoc (-((n:ℝ)+1)),
    intervalIntegral.integral_const_mul,zero_sub] at h
  rw [neg_mul,neg_neg] at h
  rw [mul_comm]
  exact h

theorem beta_factorial (n j : ℕ) :
    betaNat n j * ((n+j+1).descFactorial (n+1) : ℝ) = n.factorial := by
  induction n generalizing j with
  | zero =>
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (f := fun t => t^(j+1)) (f' := fun t => ((j:ℝ)+1)*t^j)
      (fun t _ => by simpa using! hasDerivAt_pow (j+1) t)
      ((show Continuous (fun t : ℝ => ((j:ℝ)+1)*t^j) by fun_prop).intervalIntegrable _ _)
    simp [intervalIntegral.integral_const_mul] at hh
    simpa [betaNat,Nat.descFactorial_succ,mul_comm] using hh
  | succ n ih =>
    rw [Nat.descFactorial_succ _ (n+1),show n+1+j+1-(n+1) = j+1 by omega,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one, ← mul_assoc, beta_step,
      show n+1+j+1 = n+(j+1)+1 by omega,mul_assoc,ih,Nat.factorial_succ]
    push_cast
    rfl

theorem density_deriv {v : H} (hv : v ∈ powers n) :
    ∀ᵐ x ∂μ, ContDiffAt ℝ (↑(n+1:ℕ)) (integralPart n v) x ∧
      iteratedDeriv (n+1) (integralPart n v) x = (n.factorial:ℝ)*v x := by
  have ho : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 := by
    rw [μ, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hn (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ∀ᶠ y in 𝓝 x, y ∈ Icc (0:ℝ) 1 :=
    Icc_mem_nhds hx.1 hx.2
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j,_,rfl⟩ := h
    filter_upwards [ho,mon_ae j] with x hx he
    have hh : integralPart n (mon j) =ᶠ[𝓝 x] (fun y => betaNat n j*y^(n+j+1)) :=
      (hn x hx).mono fun y hy => integralPart_mon n j hy
    refine ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) hh,?_⟩
    rw [(hh.iteratedDeriv _).eq_of_nhds,iteratedDeriv_const_mul_field,iteratedDeriv_pow,
      ← mul_assoc,beta_factorial,show n+j+1-(n+1)=j by omega,he]
  | zero =>
    filter_upwards [ho,Lp.coeFn_zero ℝ 2 μ] with x hx he
    have hh : integralPart n (0:H) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [hn x hx] with y hy
      simp [integralPart_eq n _ hy]
    refine ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) hh,?_⟩
    rw [(hh.iteratedDeriv _).eq_of_nhds,iteratedDeriv_const,he]
    simp
  | add a b _ _ ha hb =>
    filter_upwards [ho,ha,hb,Lp.coeFn_add a b] with x hx ha' hb' he
    have hh : integralPart n (a+b) =ᶠ[𝓝 x] (integralPart n a + integralPart n b) := by
      filter_upwards [hn x hx] with y hy
      simp only [Pi.add_apply,integralPart_eq n _ hy,inner_add_right]
    refine ⟨(ha'.1.add hb'.1).congr_of_eventuallyEq hh,?_⟩
    rw [(hh.iteratedDeriv _).eq_of_nhds,iteratedDeriv_add ha'.1 hb'.1,ha'.2,hb'.2,
      he,Pi.add_apply,mul_add]
  | smul a v _ hv =>
    filter_upwards [ho,hv,Lp.coeFn_smul a v] with x hx hv' he
    have hh : integralPart n (a • v) =ᶠ[𝓝 x] (fun y => a*integralPart n v y) := by
      filter_upwards [hn x hx] with y hy
      simp only [integralPart_eq n _ hy,real_inner_smul_right]
    refine ⟨(contDiffAt_const.mul hv'.1).congr_of_eventuallyEq hh,?_⟩
    rw [(hh.iteratedDeriv _).eq_of_nhds,iteratedDeriv_const_mul_field,hv'.2,he,
      Pi.smul_apply,smul_eq_mul]
    ring

theorem primal_jet_deriv (u : Primal n) (x : ℝ) :
    iteratedDeriv (n+1) u.left x = 0 := by
  unfold Primal.left
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),iteratedDeriv_const,
    if_neg (Nat.succ_ne_zero _),zero_add,iteratedDeriv_fun_sum (fun _ _ => by fun_prop)]
  apply Finset.sum_eq_zero
  intro j _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul,mul_zero]

theorem actual_deriv (u : Primal n) (hp : u.p ∈ powers n) :
    ∀ᵐ x ∂μ, iteratedDeriv (n+1) u.value x = ((n+1).factorial : ℝ) * u.p x := by
  filter_upwards [density_deriv hp] with x hx
  change iteratedDeriv (n+1) (fun t => u.left t + ((n:ℝ)+1)*integralPart n u.p t) x = _
  rw [iteratedDeriv_fun_add (by unfold Primal.left; fun_prop) (contDiffAt_const.mul hx.1),
    primal_jet_deriv,zero_add,iteratedDeriv_const_mul_field,hx.2,Nat.factorial_succ]
  push_cast
  ring

theorem minimum_energy_integral (n : ℕ) (L : ℝ) :
    (minimizer n L).energy =
      ∫ x in (0:ℝ)..1, (iteratedDeriv (n+1) (minimizer n L).value x)^2 := by
  rw [energy_integral,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [actual_deriv (minimizer n L) (best_polynomial n L)] with x hx
  rw [hx]

end TetrationEnergy.Single
