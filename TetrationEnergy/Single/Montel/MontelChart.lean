import TetrationEnergy.Single.Montel.MontelCorners
import TetrationEnergy.Single.Montel.MontelTrace

/-!
Disk trace hypotheses from the geometry of a single chart. The corner
exponent d can be any real number below 1. After squaring and dividing
by the weight the angular exponent is 1 - 2d > -1.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory Real

variable {T p d L : ℝ} {F G X : ℂ → ℂ}

theorem CornerControl.congr (h : CornerControl T p F) (he : EqOn G F (away T)) :
    CornerControl T p G := by
  refine ⟨h.1.congr he, ?_⟩
  intro a ha
  obtain ⟨C, hc⟩ := h.2 a ha
  refine ⟨C, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with z hz hmem
  rwa [he hmem]

theorem CornerControl.continuousOn_mul (h : CornerControl T p F)
    (hg : ContinuousOn G (closedBall (0 : ℂ) 1)) :
    CornerControl T p (fun z => G z * F z) := by
  obtain ⟨M, hm⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hg
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨(hg.mono (fun _ hz => hz.1)).mul h.1, fun _ _ => ⟨M*C, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hm _ hz.1) (hb _ hz) (norm_nonneg _) ((norm_nonneg _).trans (hm _ hz.1))

theorem CornerControl.trace_integrable (h : CornerControl T p F)
    (hT : T ∈ Ioo (0 : ℝ) π) (hp : 0 < p) :
    IntervalIntegrable (fun t => ‖F (circleMap 0 1 (-t))‖^2 /
      ‖diskFactor T (circleMap 0 1 (-t))‖) volume 0 (2*π) := by
  obtain ⟨C, _, hb⟩ := h.bound
  obtain ⟨J, hJ, _, he⟩ := h.extension hp
  let z := fun t : ℝ => circleMap 0 1 (-t)
  have hz : Continuous z := (continuous_circleMap _ _).comp continuous_neg
  have hc : Continuous (fun t => J (z t)) := hJ.comp_continuous hz
    (fun _ => circleMap_mem_closedBall _ zero_le_one _)
  have hm : Measurable (fun t => ‖J (z t)‖^2 / ‖diskFactor T (z t)‖) :=
    (hc.norm.pow 2).measurable.div ((diskFactor_cont T).comp hz).norm.measurable
  have hi := (intervalIntegrable_diskFactor hT
    (show -1 < p * (2 : ℕ) - 1 by push_cast; linarith) 0 (2*π)).const_mul (C^2)
  apply hi.mono_fun'
  · apply hm.aestronglyMeasurable.congr
    apply ae_restrict_of_ae
    filter_upwards [he] with t ht
    simp only [z, ht]
  · apply ae_restrict_of_ae
    filter_upwards [ae_circleMap_avoid (corners_countable T)] with t ht
    have ht' : z t ∈ away T := ⟨circleMap_mem_closedBall _ zero_le_one _, ht⟩
    have hpos := diskFactor_pos ht
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hpos.ne',
      Real.rpow_mul_natCast hpos.le, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _ ht') 2) hpos.le

/-- Only the geometry of X. No polynomials or boundary integrals occur here. -/
structure DiskGeometry (T d : ℝ) (X : ℂ → ℂ) : Prop where
  angle : T ∈ Ioo (0 : ℝ) π
  exponent : d < 1
  continuous : ContinuousOn X (closedBall (0 : ℂ) 1)
  center : X 0 = 0
  analytic : ∀ z ∈ away T, AnalyticAt ℂ X z
  regular : ∀ z ∈ away T, deriv X z ≠ 0
  corner : ∀ a ∈ corners T, ∃ C : ℝ, ∀ᶠ z in 𝓝[away T] a,
    ‖(deriv X z)⁻¹‖ ≤ C * ‖diskFactor T z‖ ^ (1-d)

theorem DiskGeometry.reciprocal (h : DiskGeometry T d X) :
    CornerControl T (1-d) (fun z => (deriv X z)⁻¹) := by
  refine ⟨?_, h.corner⟩
  intro z hz
  exact ((h.analytic z hz).deriv.continuousAt.inv₀ (h.regular z hz)).continuousWithinAt

theorem DiskGeometry.image_continuous (h : DiskGeometry T d X) (L : ℝ) :
    ContinuousOn (image L X) (closedBall (0 : ℂ) 1) :=
  (continuousOn_const.mul h.continuous).cexp

theorem DiskGeometry.image_reciprocal (h : DiskGeometry T d X) (hL : 0 < L) :
    CornerControl T (1-d) (fun z => (deriv (image L X) z)⁻¹) := by
  have hc : ContinuousOn (fun z => (image L X z * L)⁻¹) (closedBall (0 : ℂ) 1) :=
    ((h.image_continuous L).mul continuousOn_const).inv₀ (fun _ _ =>
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hL.ne'))
  apply (h.reciprocal.continuousOn_mul hc).congr
  intro z hz
  have hd := (((h.analytic z hz).differentiableAt.hasDerivAt.const_mul (L : ℂ)).cexp).deriv
  change deriv (image L X) z = image L X z * (L * deriv X z) at hd
  dsimp only
  rw [hd, ← mul_assoc, mul_inv_rev, mul_comm]

theorem DiskGeometry.controls (h : DiskGeometry T d X) (hL : 0 < L) {n : ℕ} (u : Data n) :
    CornerControl T (1-d) (pull u.A X) ∧
    CornerControl T (1-d) (pull u.B (image L X)) := by
  have ha : Continuous u.A := by unfold Data.A; fun_prop
  have hb : Continuous u.B := by unfold Data.B Data.A; fun_prop
  constructor
  · apply (h.reciprocal.continuousOn_mul (ha.comp_continuousOn h.continuous)).congr
    intro z _
    exact div_eq_mul_inv _ _
  · apply ((h.image_reciprocal hL).continuousOn_mul
      (hb.comp_continuousOn (h.image_continuous L))).congr
    intro z _
    exact div_eq_mul_inv _ _

theorem DiskGeometry.trace_integrable (h : DiskGeometry T d X) (hL : 0 < L)
    {n : ℕ} (u : Data n) :
    IntervalIntegrable (traceDensity L T X u) volume 0 (2*π) := by
  obtain ⟨hA, hB⟩ := h.controls hL u
  have hp := sub_pos.mpr h.exponent
  apply ((hA.trace_integrable h.angle hp).add (hB.trace_integrable h.angle hp)).congr
  intro t _
  simp only [traceDensity, diskFactor, add_div]

/-- The boundary hypotheses of the normal-family extraction follow for all orders. -/
theorem DiskGeometry.diskTrace (h : DiskGeometry T d X) (hL : 0 < L) : DiskTrace L T X := by
  refine ⟨fun z hz => (h.analytic z (ball_subset_away T hz)).differentiableAt.differentiableWithinAt,
    h.center, fun z hz => h.regular z (ball_subset_away T hz), ?_⟩
  intro n u _
  obtain ⟨hA, hB⟩ := h.controls hL u
  have hp := sub_pos.mpr h.exponent
  exact ⟨h.trace_integrable hL u, hA.extension hp, hB.extension hp⟩

end TetrationEnergy.Single
