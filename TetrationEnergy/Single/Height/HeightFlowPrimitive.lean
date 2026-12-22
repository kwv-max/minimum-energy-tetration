import TetrationEnergy.Single.Height.Recover
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real analytic primitives on a neighborhood

Integrating the real power series on a short interval gives a power
series for the primitive. This local argument also applies when the
point is an endpoint of the original travel interval.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Recover
open Set Filter Topology MeasureTheory

variable {x : ℝ} {F f : ℝ → ℝ}

private theorem series_integral {c : ℕ → ℝ} {s : ℝ}
    (hf : ∀ t ∈ uIcc (0:ℝ) s, HasSum (fun n => t^n * c n) (f (x+t))) :
    HasSum (fun n => s^(n+1) * (c n / (n+1:ℝ))) (∫ t in x..x+s, f t) := by
  have hnorm := summable_norm_iff.mpr (hf s right_mem_uIcc).summable
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := s) (μ := volume) (F := fun (n : ℕ) (t : ℝ) => t^n * c n)
    (f := fun t => f (x+t)) (fun n _ => ‖s^n * c n‖)
    (fun n => (show Continuous (fun t : ℝ => t^n * c n) by fun_prop).aestronglyMeasurable)
    (by
      intro n
      filter_upwards with t ht
      have ht' : ‖t‖ ≤ ‖s‖ := by
        simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
      rw [norm_mul,norm_mul,norm_pow,norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht' _) (norm_nonneg _))
    (ae_of_all _ fun _ _ => hnorm) intervalIntegrable_const
    (ae_of_all _ fun t ht => hf t (uIoc_subset_uIcc ht))
  rw [intervalIntegral.integral_comp_add_left,add_zero] at hi
  convert! hi using 1
  funext n
  rw [intervalIntegral.integral_mul_const,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  ring

/-- Local analyticity of a primitive from analyticity of its derivative. -/
theorem analytic_of_hasDerivAt (ha : AnalyticAt ℝ f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt F (f y) y) : AnalyticAt ℝ F x := by
  obtain ⟨p,hp⟩ := ha
  let c : ℕ → ℝ
    | 0 => F x
    | n+1 => p.coeff n / (n+1:ℝ)
  refine ⟨FormalMultilinearSeries.ofScalars ℝ c,hasFPowerSeriesAt_iff.mpr ?_⟩
  have hs := hasFPowerSeriesAt_iff.mp hp
  have hc := hp.analyticAt.eventually_continuousAt
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hs
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hd.and hc)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hδ hε)] with s h
  have hs' := lt_min_iff.mp (Metric.mem_ball.mp h)
  have h₁ : ∀ t ∈ uIcc (0:ℝ) s, HasSum (fun n => t^n * p.coeff n) (f (x+t)) := by
    intro t ht
    have ht' : dist t 0 ≤ dist s 0 := by
      simpa [Real.dist_eq] using abs_sub_left_of_mem_uIcc ht
    simpa only [smul_eq_mul] using hh (ht'.trans_lt hs'.1)
  have h₂ (y : ℝ) (hy : y ∈ uIcc x (x+s)) : HasDerivAt F (f y) y ∧ ContinuousAt f y := by
    have ht : dist y x ≤ dist s 0 := by
      simpa [Real.dist_eq] using abs_sub_left_of_mem_uIcc hy
    exact he (ht.trans_lt hs'.2)
  have hi := series_integral h₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => (h₂ y hy).1)
    (ContinuousOn.intervalIntegrable fun y hy => (h₂ y hy).2.continuousWithinAt)] at hi
  rw [← hasSum_nat_add_iff' 1]
  simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,Finset.sum_range_one,
    pow_zero,one_mul,c] using! hi

end TetrationEnergy.Single.Recover
