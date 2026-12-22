import TetrationEnergy.Single.Montel.MontelCoordinate

/-!
# Recovering the common coordinate from existing chart estimates

The reciprocal bound forces at least linear separation along an
interior sequence. Otherwise Schwarz's estimate on tangent balls
would give a bounded derivative at their centers. This lets the
common-coordinate theorem be used directly with DiskGeometry and
ExteriorMap, without supplying a separate expansion or separation.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {T L κ d : ℝ} {X U : ℂ → ℂ} {a z : ℂ}

theorem DiskGeometry.separation (h : DiskGeometry T d X) (ha : a ∈ corners T) :
    ∃ᶠ z in 𝓝[ball (0 : ℂ) 1] a, ‖z-a‖ ≤ ‖X z-X a‖ := by
  by_contra! hbad
  obtain ⟨C, _, hb⟩ := h.reciprocal.bound
  have hd : Tendsto (fun z => ‖diskFactor T z‖) (𝓝 a) (𝓝 0) := by
    simpa only [diskFactor_eq_zero.mpr ha, norm_zero] using (diskFactor_cont T).norm.tendsto a
  have ht := (hd.rpow_const_nhds_zero (sub_pos.mpr h.exponent)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nhdsWithin_iff.mp hbad).and (ht.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1/4 by norm_num))))
  let ε := min (r/3) (1/2)
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1/2 := min_le_right _ _
  have he2 : 2*ε < r := by linarith [show ε ≤ r/3 from min_le_left _ _]
  let c : ℂ := ((1-ε : ℝ) : ℂ) * a
  have hc : ‖c‖ = 1-ε := by
    unfold c
    rw [norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_eq_one_of_corner ha, mul_one]
  have hca : dist c a = ε := by
    have hc' : c-a = -((ε : ℂ)*a) := by unfold c; push_cast; ring
    rw [dist_eq_norm, hc', norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg he.le, norm_eq_one_of_corner ha, mul_one]
  have hm : ball c ε ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball] at hz ⊢
    apply (dist_triangle z c 0).trans_lt
    rw [dist_zero_right, hc]
    linarith
  have hsub : ball c ε ⊆ ball a r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    exact (dist_triangle z c a).trans_lt (by linarith)
  have hu : MapsTo X (ball c ε) (closedBall (X c) (3*ε)) := by
    intro z hz
    have h1 := (hh z (hsub hz)).1 (hm hz)
    have h2 := (hh c (hsub (mem_ball_self he))).1 (hm (mem_ball_self he))
    rw [← dist_eq_norm, ← dist_eq_norm] at h1 h2
    rw [mem_closedBall]
    apply (dist_triangle (X z) (X a) (X c)).trans
    rw [dist_comm (X a)]
    rw [mem_ball] at hz
    linarith [dist_triangle z c a]
  have hD : DifferentiableOn ℂ X (ball c ε) := fun _ hz =>
    (h.analytic _ (ball_subset_away T (hm hz))).differentiableAt.differentiableWithinAt
  have hle := Complex.norm_deriv_le_div_of_mapsTo_ball hD hu he
  rw [mul_div_cancel_right₀ _ he.ne'] at hle
  have hcm := ball_subset_away T (hm (mem_ball_self he))
  have hlt := (hb c hcm).trans_lt (hh c (hsub (mem_ball_self he))).2
  rw [norm_inv, ← one_div, div_lt_iff₀ (norm_pos_iff.mpr (h.regular _ hcm))] at hlt
  linarith

theorem arcs_of_open_arcs (hT : T ∈ Ioo (0 : ℝ) π)
    (hX : ContinuousOn X (closedBall (0 : ℂ) 1))
    (hU : ContinuousOn U (closedBall (0 : ℂ) 1))
    (harc : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T, U z = z * arcChart L T X z (conj z))
    (hz : z ∈ sphere (0 : ℂ) 1) : U z = z * arcChart L T X z (conj z) := by
  by_cases ha : z ∈ corners T
  · have hu := hU.comp_continuous (continuous_circleMap 0 1)
      (fun _ => circleMap_mem_closedBall _ zero_le_one _)
    have hyc : ContinuousOn (image L X) (closedBall (0 : ℂ) 1) :=
      (continuousOn_const.mul hX).cexp
    have hy : Continuous (fun t => image L X (conj (circleMap 0 1 t))) :=
      hyc.comp_continuous (Complex.continuous_conj.comp (continuous_circleMap 0 1))
        (fun _ => mem_closedBall_zero_iff.mpr (by simp))
    have he : EqOn (fun t => U (circleMap 0 1 t))
        (fun t => circleMap 0 1 t * image L X (conj (circleMap 0 1 t))) (Ioo (-T) T) := by
      intro t ht
      have hh := harc _ ⟨circleMap_mem_sphere _ zero_le_one t, (Contour.right_away hT ht).2⟩
      simpa only [arcChart, circleMap_zero_re, one_mul, if_neg (Contour.right_cos hT ht).not_gt]
        using hh
    have he' := he.closure hu ((continuous_circleMap 0 1).mul hy)
    rw [closure_Ioo (show -T ≠ T by linarith [hT.1])] at he'
    rw [arcChart, Corner.real_corner ha, if_neg (lt_irrefl _)]
    rcases ha with rfl | heq
    · exact he' (right_mem_Icc.mpr (by linarith [hT.1]))
    · rw [Set.mem_singleton_iff.mp heq]
      exact he' (left_mem_Icc.mpr (by linarith [hT.1]))
  · exact harc z ⟨hz, ha⟩

theorem ExteriorMap.arcs_all (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (hz : z ∈ sphere (0 : ℂ) 1) : U z = z * arcChart L T X z (conj z) := by
  refine arcs_of_open_arcs hx.angle hx.continuous h.continuous (fun q hq => ?_) hz
  rw [← Complex.inv_eq_conj (mem_sphere_zero_iff_norm.mp hq.1)]
  exact (h.arcs q hq).eq_of_nhds

theorem reflect_closed (hc : ContinuousOn X (closedBall (0 : ℂ) 1))
    (hr : ∀ z ∈ ball (0 : ℂ) 1, X (conj z) = conj (X z)) (hz : z ∈ closedBall (0 : ℂ) 1) :
    X (conj z) = conj (X z) := by
  have he : EqOn (fun q => X (conj q)) (fun q => conj (X q)) (ball (0 : ℂ) 1) :=
    fun _ h => hr _ h
  exact he.of_subset_closure (hc.comp Complex.continuous_conj.continuousOn
    (fun _ h => mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_conj]
      exact mem_closedBall_zero_iff.mp h))) (Complex.continuous_conj.comp_continuousOn hc)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero]) hz

theorem WeldedCharts.of_maps (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U)
    (hr : ∀ z ∈ ball (0 : ℂ) 1, X (conj z) = conj (X z))
    (hP : X (circleMap 0 1 T) = Fixed.P L) : WeldedCharts L κ T X U := by
  refine ⟨hx.angle, hx.center, hu.center, hx.continuous, hu.continuous, hx.analytic,
    hu.analytic, hx.regular, hu.regular, hP, ?_, fun _ hz => hu.arcs_all hx hz,
    fun _ ha => hx.separation ha⟩
  rw [← conj_circleMap_zero, reflect_closed hx.continuous hr
    (circleMap_mem_closedBall _ zero_le_one _), hP]

theorem ExteriorMap.common (hu : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (hc : Fixed.Certificate L) (hr : ∀ z ∈ ball (0 : ℂ) 1, X (conj z) = conj (X z))
    (hP : X (circleMap 0 1 T) = Fixed.P L) :
    Strip.CommonCoordinate T (Strip.delta (Fixed.u L) (Fixed.δ L)) X (image L X) :=
  (WeldedCharts.of_maps hx hu hr hP).common hc

end TetrationEnergy.Single
