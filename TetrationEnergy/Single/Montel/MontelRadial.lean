import TetrationEnergy.Single.Contour.ContourControl

/-!
Radial limits for functions continuous up to the circle off two corners.
The only bound used is on the punctured closed disk near each corner.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory Real
variable {T p : ℝ} {F : ℂ → ℂ}

theorem CornerControl.boundary_integrable (h : CornerControl T p F)
    (hT : T ∈ Ioo (0 : ℝ) π) (hp : -1 < p) :
    IntervalIntegrable (fun t => ‖F (circleMap 0 1 t)‖) volume 0 (2*π) := by
  obtain ⟨C, _, hb⟩ := h.bound
  let s := {t : ℝ | diskFactor T (circleMap 0 1 t) ≠ 0}
  have hs : IsOpen s :=
    isOpen_ne_fun ((diskFactor_cont T).comp (continuous_circleMap _ _)) continuous_const
  have hs' : ∀ᵐ t : ℝ, t ∈ s :=
    (Contour.circle_away_ae T).mono fun _ ht => mt diskFactor_eq_zero.mp ht.2
  have hc : ContinuousOn (fun t => ‖F (circleMap 0 1 t)‖) s :=
    (h.1.comp (continuous_circleMap _ _).continuousOn (fun _ ht =>
      ⟨circleMap_mem_closedBall 0 zero_le_one _, mt diskFactor_eq_zero.mpr ht⟩)).norm
  have hm := hc.aestronglyMeasurable (μ := volume) hs.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hs'] at hm
  apply ((Contour.factor_power_integrable hT hp 0 (2*π)).const_mul C).mono_fun'
    (hm.mono_measure Measure.restrict_le_self)
  apply ae_restrict_of_ae
  filter_upwards [Contour.circle_away_ae T] with t ht
  rw [norm_norm]
  exact hb _ ht

theorem CornerControl.radial_majorant (h : CornerControl T p F)
    (hT : T ∈ Ioo (0 : ℝ) π) (hp : -1 < p) (hp' : p ≤ 0) :
    ∃ b : ℝ → ℝ, IntervalIntegrable b volume 0 (2*π) ∧
      ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ t : ℝ, ‖F (circleMap 0 r t)‖ ≤ b t := by
  obtain ⟨C, _, hb⟩ := Contour.control_shrink h hp'
  refine ⟨_, (Contour.factor_power_integrable hT hp 0 (2*π)).const_mul C, ?_⟩
  filter_upwards [Contour.near_one] with r hr
  filter_upwards [Contour.circle_away_ae T] with t ht
  simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using
    hb r (Ico_subset_Icc_self hr) _ ht (by simp)

theorem CornerControl.radial_convergence (h : CornerControl T p F) :
    ∀ᵐ t : ℝ, Tendsto (fun r => ‖F (circleMap 0 r t)‖) (𝓝[<] (1 : ℝ))
      (𝓝 ‖F (circleMap 0 1 t)‖) := by
  filter_upwards [Contour.circle_away_ae T] with t ht
  simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using (Contour.control_limit h ht).norm

end TetrationEnergy.Single
