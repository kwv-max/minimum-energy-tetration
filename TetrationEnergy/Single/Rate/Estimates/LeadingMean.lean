import TetrationEnergy.Single.Rate.Basic

/-! Boundary mean value with integrable corner singularities. Retaining
the complex integral until after subtraction preserves its cancellation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric
open scoped ComplexConjugate

variable {L κ T d u δ p ν : ℝ} {X U W H S F : ℂ → ℂ} {D : ℝ → ℝ}

theorem boundary_mean (h : CornerControl T p F) (hT : T ∈ Ioo (0:ℝ) π)
    (hp : -1 < p) (hq : p ≤ 0) (hd : DifferentiableOn ℂ F disk) :
    ‖F 0‖ = (2*π)⁻¹ * ‖∫ t in (0:ℝ)..(2*π), F (circleMap 0 1 t)‖ := by
  have ht := (Contour.control_circle_limit h hT hp hq 0 (2*π)).norm.const_mul ((2*π)⁻¹)
  apply tendsto_nhds_unique _ ht
  apply tendsto_const_nhds.congr'
  filter_upwards [Contour.near_one] with ρ hρ
  have hr : 0 < ρ := by linarith only [hρ.1]
  have hf : DiffContOnCl ℂ F (ball 0 |ρ|) :=
    hd.diffContOnCl_ball (closedBall_subset_ball (by rw [abs_of_pos hr]; exact hρ.2))
  have hm := congrArg norm hf.circleAverage.symm
  rwa [circleAverage_def,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at hm

theorem circle_integrable (h : CornerControl T p F) (hT : T ∈ Ioo (0:ℝ) π)
    (hp : -1 < p) :
    IntervalIntegrable (fun t => F (circleMap 0 1 t)) volume 0 (2*π) := by
  have hr := Contour.control_interval h hT hp (show -T ≤ T by linarith only [hT.1])
    (fun _ ht => Contour.right_away hT ht)
  have hl := Contour.control_interval h hT hp (show T ≤ 2*π-T by linarith only [hT.2])
    (fun _ ht => Contour.left_away hT ht)
  have hper : Function.Periodic (fun t => F (circleMap 0 1 t)) (2*π) :=
    fun t => congrArg F (periodic_circleMap 0 1 t)
  apply hper.intervalIntegrable (t := -T) Real.two_pi_pos.ne'
  rw [show -T + 2*π = 2*π-T by ring]
  exact hr.trans hl

def principalMoment (T : ℝ) (S : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  z^(n+1) * S (conj z) / Contour.root T z

theorem principal_control (hs : Profile L T d X H S) (n : ℕ) :
    CornerControl T (1/2-d) (principalMoment T S n) := by
  have hc : CornerControl T (1-d) (fun z => S (conj z)) := by
    obtain ⟨C,_,hb⟩ := hs.control.bound
    refine ⟨hs.control.1.comp Complex.continuous_conj.continuousOn
      (fun _ hz => Contour.conj_away hz),fun _ _ => ⟨C,?_⟩⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Contour.factor_norm_conj] using hb _ (Contour.conj_away hz)
  have hp := hc.continuousOn_mul
    (show ContinuousOn (fun z : ℂ => z^(n+1)) (closedBall 0 1) by fun_prop)
  rw [show 1/2-d = 1-d + -(1/2) by ring]
  exact (Contour.control_mul hp (Contour.control_inv_root T)).congr
    (fun _ _ => div_eq_mul_inv _ _)

theorem constant_test (h : ExteriorMap L κ T d X U) :
    CornerControl T (1/2-d) (fun _ => (1:ℂ)) :=
  (h.reciprocal.continuousOn_mul h.den_continuous).congr
    (fun _ hz => (mul_inv_cancel₀ (h.den_ne hz)).symm)

theorem constant_growth : Contour.Growth (fun _ => (1:ℂ)) 1 := by
  intro z hz
  have hp : 0 < 1-‖z‖^2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide))
  rw [norm_one,le_div_iff₀ (Real.sqrt_pos.mpr hp),one_mul,Real.sqrt_le_iff]
  exact ⟨zero_le_one,by linarith only [sq_nonneg ‖z‖]⟩

theorem principal_small (h : ExteriorMap L κ T d X U) (hm : SmallMoments T d ν S) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖∫ t in (0:ℝ)..(2*π), principalMoment T S n (circleMap 0 1 t)‖ ≤ C * decay ν n := by
  obtain ⟨C,hC,hb⟩ := hm
  refine ⟨C,hC,fun n => ?_⟩
  have hp : Function.Periodic (fun t => principalMoment T S n (circleMap 0 1 t)) (2*π) :=
    fun t => congrArg (principalMoment T S n) (periodic_circleMap 0 1 t)
  have he := hp.intervalIntegral_add_eq (-T) 0
  rw [zero_add,show -T + 2*π = 2*π-T by ring] at he
  rw [← he]
  simpa only [moment,mul_one,principalMoment] using
    hb n _ 1 (differentiableOn_const _) (constant_test h) constant_growth

end TetrationEnergy.Single.Rate
