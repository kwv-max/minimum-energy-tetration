import TetrationEnergy.Single.Contour.ContourControl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Boundary mean value at integrable corner singularities

Apply the disk mean value theorem at radii below 1. The radial comparison
for the two angular factors supplies a single integrable majorant.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
variable {F V U : ℂ → ℂ} {T p a b κ : ℝ}

theorem control_interval (h : CornerControl T p F) (hT : T ∈ Ioo (0:ℝ) π)
    (hp : -1 < p) (hab : a ≤ b) (ha : ∀ t ∈ Ioo a b, circleMap 0 1 t ∈ away T) :
    IntervalIntegrable (fun t => F (circleMap 0 1 t)) volume a b := by
  obtain ⟨C,_,hc⟩ := h.bound
  have hi := (factor_power_integrable hT hp a b).const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi ⊢
  refine Integrable.mono' hi
    ((h.1.comp (continuous_circleMap _ _).continuousOn ha).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hc _ (ha t ht)

theorem control_circle_limit (h : CornerControl T p F) (hT : T ∈ Ioo (0:ℝ) π)
    (hp : -1 < p) (hq : p ≤ 0) (a b : ℝ) :
    Tendsto (fun ρ : ℝ => ∫ t in a..b, F (circleMap 0 ρ t)) (𝓝[<] (1:ℝ))
      (𝓝 (∫ t in a..b, F (circleMap 0 1 t))) := by
  obtain ⟨C,_,hc⟩ := control_shrink h hq
  have hi := (factor_power_integrable hT hp a b).const_mul C
  have he (ρ t : ℝ) : circleMap 0 ρ t = (ρ:ℂ) * circleMap 0 1 t := by simp [circleMap_zero]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun ρ t => F (circleMap 0 ρ t)) _ ?_ ?_ hi ?_
  · filter_upwards [near_one] with ρ hρ
    have hm : ∀ t, circleMap 0 ρ t ∈ away T := by
      intro t
      rw [he]
      exact ball_subset_away T (dilate_maps hρ (circleMap_mem_closedBall _ zero_le_one _))
    exact (h.1.comp_continuous (continuous_circleMap _ _) hm).aestronglyMeasurable
  · filter_upwards [near_one] with ρ hρ
    filter_upwards [circle_away_ae T] with t ht
    intro _
    rw [he]
    exact hc _ (Ico_subset_Icc_self hρ) _ ht (by simp)
  · filter_upwards [circle_away_ae T] with t ht
    intro _
    exact (control_limit h ht).congr' (Eventually.of_forall fun ρ => congrArg F (he ρ t).symm)

/-- A holomorphic integrand vanishing at 0 has integral zero on the full
boundary, even for the singular traces used in the welding problem. -/
theorem control_mean_zero (h : CornerControl T p F) (hT : T ∈ Ioo (0:ℝ) π)
    (hp : -1 < p) (hq : p ≤ 0) (hd : DifferentiableOn ℂ F (ball 0 1)) (h0 : F 0 = 0) :
    (∫ t in (-T)..(2*π-T), F (circleMap 0 1 t)) = 0 := by
  have ht := control_circle_limit h hT hp hq 0 (2*π)
  have hz : (∫ t in (0:ℝ)..(2*π), F (circleMap 0 1 t)) = 0 := by
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [near_one] with ρ hρ
    have hr : 0 < ρ := by linarith [hρ.1]
    have hf : DiffContOnCl ℂ F (ball 0 |ρ|) :=
      hd.diffContOnCl_ball (closedBall_subset_ball (by rw [abs_of_pos hr]; exact hρ.2))
    have hm := hf.circleAverage
    rw [circleAverage_def,h0,smul_eq_zero] at hm
    exact (hm.resolve_left (by positivity)).symm
  have hper : Function.Periodic (fun t => F (circleMap 0 1 t)) (2*π) :=
    fun t => congrArg F (periodic_circleMap 0 1 t)
  simpa only [zero_add,show -T + 2*π = 2*π-T by ring] using
    (hper.intervalIntegral_add_eq (-T) 0).trans (by simpa only [zero_add] using hz)

/-- The radial condition on the right arc is automatic from the local
exterior reciprocal bound. -/
theorem regular_circle (hT : T ∈ Ioo (0:ℝ) π) (hp : -1 < p) (hq : p ≤ 0)
    (hv : CornerControl T p (fun z => (V z)⁻¹)) (hn : ∀ z ∈ away T, V z ≠ 0) :
    Regular V (circleMap 0 1) (-T) T := by
  have hle : -T ≤ T := by linarith [hT.1]
  refine ⟨hle, (continuous_circleMap _ _).continuousOn,
    fun _ _ => circleMap_mem_closedBall _ zero_le_one _,
    fun _ _ => (hasDerivAt_circleMap _ _ _).differentiableAt,?_,
    fun t ht => hn _ (right_away hT ht),?_⟩
  · rw [funext (deriv_circleMap _ _)]
    exact ((continuous_circleMap _ _).mul continuous_const).continuousOn
  · obtain ⟨C,_,hc⟩ := control_shrink hv hq
    have hi := (factor_power_integrable hT hp (-T) T).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle] at hi
    refine ⟨_,hi,?_⟩
    intro ρ hρ t ht
    rw [div_eq_mul_inv,norm_mul,deriv_circleMap,norm_mul,norm_circleMap_zero,
      abs_one,Complex.norm_I,one_mul,one_mul]
    exact hc _ hρ _ (right_away hT ht) (by simp)

theorem geometry_of_control (hκ : 0 < κ) (hT : T ∈ Ioo (0:ℝ) π)
    (hp : -1 < p) (hq : p ≤ 0)
    (hu : ContinuousOn U (closedBall 0 1)) (hv : ContinuousOn V (closedBall 0 1))
    (hU : DifferentiableOn ℂ U (ball 0 1)) (hV : DifferentiableOn ℂ V (ball 0 1))
    (hn : ∀ z ∈ away T, V z ≠ 0)
    (hc : CornerControl T p (fun z => (V z)⁻¹))
    (hpath : Chain κ U V (circleMap 0 1 (-T)) (circleMap 0 1 T)) :
    Geometry κ T U V :=
  ⟨hκ,hu,⟨hv,fun z hz => hn z (ball_subset_away T hz)⟩,hU,hV,
    regular_circle hT hp hq hc hn,hpath⟩

end TetrationEnergy.Single.Contour
