import TetrationEnergy.Single.ExteriorDisk
import TetrationEnergy.Single.Primal

/-! Single-order minimizers. The minimization theorems have no
chart assumptions. The convergence theorem explicitly lists the
complex analytic results still required. -/
noncomputable section
namespace TetrationEnergy.Single
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

theorem energy_integral {n : ℕ} (u : Primal n) :
    u.energy = ∫ t in (0:ℝ)..1, (((n+1).factorial : ℝ) * u.p t)^2 := by
  rw [Primal.energy, ← real_inner_self_eq_norm_sq, L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.inner_apply]
  ring

theorem minimum_at_endpoints {n : ℕ} {L : ℝ} (hL : 0 < L)
    {u : Primal n} (hu : u.IsMinimum L) : u.value 0 = 1 ∧ u.value 1 = L := by
  rw [(primal_unique n hL).unique hu (is_minimizer n hL), minimizer,
      raw_value _ (left_mem_Icc.mpr zero_le_one), raw_value _ (right_mem_Icc.mpr zero_le_one)]
  exact ⟨value_zero _,value_one ((glued_iff hL _).mpr (best_fits n hL))⟩

theorem minimum_uniform_of_trace {L κ T : ℝ} {X U V : ℂ → ℂ}
    (hL : 0 < L) (hk : 1 < κ) (α : ℝ → ℝ) (hd : ∀ x ∈ Icc (0:ℝ) 1, deriv α x ≠ 0)
    (hc : CompactLift L κ (traceGauge L T X) (deriv α))
    (hs : StripEstimates L κ (traceGauge L T X)) (ht : RadialTrace L κ T X U V)
    (u : ∀ n, Primal n) (hu : ∀ n, (u n).IsMinimum L) :
    TendstoUniformlyOn (fun n => (u n).value)
      (fun x => deriv α 0 / deriv α x) atTop (Icc 0 1) := by
  have h := single_uniform_of_trace hL hk α hd hc hs ht
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  intro x hx
  rw [(primal_unique n hL).unique (hu n) (is_minimizer n hL),minimizer,raw_value _ hx]
  exact hn x hx

end TetrationEnergy.Single
