import TetrationEnergy.Single.Rate.Reference.CollarBase
import TetrationEnergy.Single.Rate.Fourier.MomentShift
import TetrationEnergy.Single.Geometry.MapsDisk

/-! A left-end expansion gives linear vanishing at both corners. The
square-root bound obtained by lowering the exponent yields the weighted
disk growth estimate. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open scoped ComplexConjugate

theorem corner_weaken {T r s : ℝ} {S : ℂ → ℂ} (hc : CornerControl T r S) (h : s ≤ r) :
    CornerControl T s S :=
  control_weaken hc h

namespace EndExpansion
open Maps
variable {T ν : ℝ} {S J : ℂ → ℂ}

private theorem linear_bound (hT : T ∈ Ioo (0:ℝ) π)
    (hj : AnalyticAt ℂ J (a T)) (h₀ : J (a T) = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝[away T] (a T), ‖J w‖ ≤ B * ‖diskFactor T w‖ := by
  let q := fun w => dslope J (a T) w / (w - b T)
  have hc : ContinuousAt q (a T) :=
    (continuousAt_dslope_same.mpr hj.differentiableAt).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (a_ne_b hT))
  refine ⟨‖q (a T)‖+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hc.norm.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one _))] with w hw hb
  have hn : w - b T ≠ 0 := sub_ne_zero.mpr (fun h => hw.2 (Or.inr h))
  have he : J w = q w * diskFactor T w := by
    have hh := sub_smul_dslope J (a T) w
    rw [h₀,sub_zero,smul_eq_mul] at hh
    change J w = dslope J (a T) w / (w-b T) * ((w-a T)*(w-b T))
    rw [mul_comm (w-a T),← mul_assoc,div_mul_cancel₀ _ hn,mul_comm,hh]
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _)

theorem left (he : EndExpansion T ν S) (hT : T ∈ Ioo (0:ℝ) π) (hν : 1 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝[away T] (a T), ‖S w‖ ≤ B * ‖diskFactor T w‖ := by
  obtain ⟨J,U,R,C,hj,h₀,hC,_,hu,hb⟩ := he
  obtain ⟨A,hA,ha⟩ := linear_bound hT hj h₀
  obtain ⟨B,hB,hq⟩ := linear_bound hT (frac_analytic (a_ne_b hT))
    (by simp [frac,Corner.parameter])
  refine ⟨C*B+A,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hq,(logParam_left hT).eventually
    (eventually_lt_atBot (min R 0))] with w hw ha' hq' hx
  obtain ⟨hr,hn⟩ := lt_min_iff.mp hx
  have hz := logParam_mem hT hw
  have hh := hb (logParam T w) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩ hr
  rw [hu _ hz hr,chi_logParam hT hw] at hh
  have hf : Real.exp (ν*(logParam T w).re) ≤ ‖frac T w‖ := by
    rw [← exp_logParam hw,Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith only [mul_lt_mul_of_neg_right hν hn])
  rw [add_mul,mul_assoc]
  exact (norm_le_norm_sub_add (S w) (J w)).trans
    (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (hf.trans hq') hC.le)) ha')

theorem control (he : EndExpansion T ν S) (hT : T ∈ Ioo (0:ℝ) π) (hν : 1 < ν)
    (ha : AnalyticOnNhd ℂ S (away T)) (hs : ∀ z ∈ away T, S (conj z) = conj (S z)) :
    CornerControl T 1 S := by
  obtain ⟨B,_,hb⟩ := he.left hT hν
  refine ⟨ha.continuousOn,fun w hw => ⟨B,?_⟩⟩
  rcases hw with rfl|hw
  · simpa only [Real.rpow_one] using hb
  change w = b T at hw
  subst w
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[away T] (b T)) (𝓝[away T] (a T)) := by
    have hh : conj (b T) = a T := by rw [b,conj_circleMap_zero,neg_neg]
    rw [← hh]
    exact Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hz => Contour.conj_away hz)
  filter_upwards [self_mem_nhdsWithin,ht.eventually hb] with z hz he'
  simpa only [hs z hz,Complex.norm_conj,Contour.factor_norm_conj,Real.rpow_one] using he'

theorem growth (he : EndExpansion T ν S) (hT : T ∈ Ioo (0:ℝ) π) (hν : 1 < ν)
    (ha : AnalyticOnNhd ℂ S (away T)) (hs : ∀ z ∈ away T, S (conj z) = conj (S z)) :
    ∃ B : ℝ, 0 < B ∧ DiskGrowth T B S := by
  have hc := corner_weaken (he.control hT hν ha hs) (by norm_num : (1:ℝ)/2 ≤ 1)
  obtain ⟨B,hB,hb⟩ := hc.bound
  refine ⟨B,hB,fun z hz => ?_⟩
  have hn := hb z (ball_subset_away T hz)
  rw [← Real.sqrt_eq_rpow] at hn
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _)] at hh
  exact (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))).trans hh

end EndExpansion
end TetrationEnergy.Single.Rate
