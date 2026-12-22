import TetrationEnergy.JetMinimum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! 매끄러운 함수의 실제 도함수를 L² 자료로 보낸다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

variable {k i : ℕ} {g : ℝ → ℝ}

theorem mem_unit {f : ℝ → ℝ} (h : Continuous f) : MemLp f 2 μ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn h.continuousOn
  refine MemLp.of_bound h.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx
  exact hB x hx

private theorem nat_inf (n : ℕ) : (n : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)

def smoothJets (k : ℕ) (h : ContDiff ℝ ∞ g) : Space k :=
  WithLp.toLp 2 fun j : Fin k =>
    (mem_unit (h.continuous_iteratedDeriv (j.val+1) (nat_inf _).le)).toLp _

theorem smooth_pair (h : ContDiff ℝ ∞ g) (hi : i < k) {q : H} {p : ℝ → ℝ}
    (hq : (fun x => q x) =ᵐ[μ] p) :
    pairing k i q (smoothJets k h) = ∫ x in (0:ℝ)..1, p x * iteratedDeriv (i+1) g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  unfold pairing
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def, entry, dif_pos hi]
  apply integral_congr_ae
  filter_upwards [hq, (mem_unit (h.continuous_iteratedDeriv (i+1) (nat_inf _).le)).coeFn_toLp] with x hx he
  rw [Real.inner_apply, hx]
  exact congrArg (p x * ·) he

theorem smooth_mean (h : ContDiff ℝ ∞ g) (hi : i < k) :
    pairing k i oneH (smoothJets k h) = iteratedDeriv i g 1 - iteratedDeriv i g 0 := by
  unfold oneH
  rw [smooth_pair h hi (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp]
  simp only [one_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((h.continuous_iteratedDeriv (i+1) (nat_inf _).le).intervalIntegrable _ _)
  intro x _
  rw [iteratedDeriv_succ]
  exact (h.differentiable_iteratedDeriv i (nat_inf _) x).hasDerivAt

private theorem parts (h : ContDiff ℝ ∞ g) (hi : i+1 < k)
    {q q' : H} {p p' : ℝ → ℝ}
    (hq : (fun x => q x) =ᵐ[μ] p) (hq' : (fun x => q' x) =ᵐ[μ] p')
    (hp : ∀ x, HasDerivAt p (p' x) x) (hp' : Continuous p') :
    pairing k i q' (smoothJets k h) + pairing k (i+1) q (smoothJets k h) =
    p 1 * iteratedDeriv (i+1) g 1 - p 0 * iteratedDeriv (i+1) g 0 := by
  rw [smooth_pair h (Nat.lt_of_succ_lt hi) hq',smooth_pair h hi hq]
  have h₁ := h.continuous_iteratedDeriv (i+1) (nat_inf _).le
  have h₂ := h.continuous_iteratedDeriv (i+1+1) (nat_inf _).le
  have hp₁ : Continuous p := continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)
  rw [← intervalIntegral.integral_add (f := fun x => p' x * iteratedDeriv (i+1) g x)
    (g := fun x => p x * iteratedDeriv (i+1+1) g x) ((hp'.mul h₁).intervalIntegrable _ _)
    ((hp₁.mul h₂).intervalIntegrable _ _)]
  apply intervalIntegral.integral_deriv_mul_eq_sub (fun x _ => hp x) _
    (hp'.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
  intro x _
  rw [iteratedDeriv_succ (n := i+1)]
  exact (h.differentiable_iteratedDeriv (i+1) (nat_inf _) x).hasDerivAt

theorem smooth_weak (h : ContDiff ℝ ∞ g) (k : ℕ) : Weak (smoothJets k h) := by
  intro i hi q
  have he := parts h hi q.mem.coeFn_toLp q.mem'.coeFn_toLp
    (fun x => (q.smooth.differentiable one_ne_zero x).hasDerivAt) (q.smooth.continuous_deriv le_rfl)
  rw [q.atLeft, q.atRight, zero_mul, zero_mul, sub_zero] at he
  exact he

theorem smooth_left (h : ContDiff ℝ ∞ g) (hi : i+1 < k) :
    traceAt k i 0 (smoothJets k h) = iteratedDeriv (i+1) g 0 := by
  have hk : (fun x => K 0 x) =ᵐ[μ] fun x => x-1 := by
    have hx : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 := by
      unfold μ
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [(kernel_mem 0).coeFn_toLp,hx] with x he h'
    exact he.trans (if_pos h'.1)
  have he := parts h hi hk (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp
    (fun x => (hasDerivAt_id' x).sub_const 1) continuous_const
  simp only [sub_self,zero_mul,zero_sub,neg_mul,one_mul,neg_neg] at he
  exact he

theorem smooth_right (h : ContDiff ℝ ∞ g) (hi : i+1 < k) :
    traceAt k i 1 (smoothJets k h) = iteratedDeriv (i+1) g 1 := by
  have hk : (fun x => K 1 x) =ᵐ[μ] fun x => x := by
    have hx : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [(kernel_mem 1).coeFn_toLp,hx] with x he h'
    exact he.trans (if_neg (not_lt.mpr h'.2))
  have he := parts h hi hk (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp
    (fun x => hasDerivAt_id' x) continuous_const
  simp only [one_mul,zero_mul,sub_zero] at he
  exact he

end TetrationEnergy.Jets
