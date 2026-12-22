import TetrationEnergy.Single.Sobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Inclusion of functions smooth near the closed unit interval in the
weak Sobolev space. The test identity is the ordinary product rule
integrated over the interval, with both boundary terms zero. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set MeasureTheory Jets

variable {n : ℕ} {v : ℝ → ℝ}

theorem WeakDerivative.of_hasDerivAt {w : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (w x) x)
    (hc : ContinuousOn w (Icc 0 1)) : WeakDerivative v w := by
  intro φ hφ _ hs
  have hp : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hpd := hp.continuous_deriv_one
  have hv : ContinuousOn v (Icc 0 1) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hs h).1.false
  have h1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hs h).2.false
  have he := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x _ => (hp.differentiable (by simp) x).hasDerivAt)
    (fun x hx => hd x (by simpa only [uIcc_of_le zero_le_one] using hx))
    (hpd.intervalIntegrable 0 1) (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_add (f := fun x => deriv φ x * v x) (g := fun x => φ x * w x)
      (hpd.continuousOn.mul hv).integrableOn_Icc
      (hp.continuous.continuousOn.mul hc).integrableOn_Icc, h0, h1, zero_mul, zero_mul,
    sub_zero] at he
  exact he

/-- A function that is Cⁿ near every point of the unit interval belongs to Hⁿ. -/
theorem InSobolev.of_contDiffAt (ha : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n v x) :
    InSobolev n v := by
  have hd (i k : ℕ) (hik : i+k ≤ n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ k (iteratedDeriv i v) x := by
    induction i generalizing k with
    | zero =>
      rw [iteratedDeriv_zero]
      rw [Nat.zero_add] at hik
      exact (ha x hx).of_le (by exact_mod_cast hik)
    | succ i ih =>
      rw [iteratedDeriv_succ]
      exact (ih (k+1) (by omega)).derivWithin (by simp)
  have hcont (i : ℕ) (hi : i ≤ n) : ContinuousOn (iteratedDeriv i v) (Icc 0 1) :=
    fun x hx => (hd i 0 hi x hx).continuousAt.continuousWithinAt
  refine ⟨fun i => iteratedDeriv i v, iteratedDeriv_zero, ?_, ?_⟩
  · intro i hi
    have hc := hcont i hi
    exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable measurableSet_Icc)).mpr
      (hc.pow 2).integrableOn_Icc
  · intro i hi
    apply WeakDerivative.of_hasDerivAt _ (hcont _ hi)
    intro x hx
    rw [iteratedDeriv_succ]
    exact ((hd i 1 hi x hx).differentiableAt (by simp)).hasDerivAt

theorem InSobolev.of_analytic (ha : AnalyticOnNhd ℝ v (Icc 0 1)) : InSobolev n v :=
  .of_contDiffAt fun x hx => (ha x hx).contDiffAt

end TetrationEnergy.Single
