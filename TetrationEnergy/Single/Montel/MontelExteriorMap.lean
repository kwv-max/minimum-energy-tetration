import TetrationEnergy.Single.Montel.MontelExterior

/-!
Construction of the exterior denominator from one reflected map U.

For z = 1/w and U(z) = z Z(w), the analytic Jacobian is
U(z) - z U'(z) = Z'(w). Multiplying by the normalized root in the
reflected disk gives V, with continuous value zero at both corners.
The same V is used in the coefficient estimate and the deformed contour.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate Classical
variable {T d L κ t : ℝ} {U X W : ℂ → ℂ} {z : ℂ}

/-- The exterior derivative in reflected coordinates. -/
def exteriorJac (U : ℂ → ℂ) (z : ℂ) : ℂ := U z - z * deriv U z

def exteriorDen (T : ℝ) (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ corners T then 0 else exteriorJac U z * Contour.root T z

/-- Left and right refer to the two arcs separated by the corners. -/
def arcChart (L T : ℝ) (X : ℂ → ℂ) (z : ℂ) : ℂ → ℂ :=
  if z.re < cos T then X else image L X

/-- Single-map exterior data. The arc identities are identities of analytic
germs. There is no independent denominator or choice of square root. -/
structure ExteriorMap (L κ T d : ℝ) (X U : ℂ → ℂ) : Prop where
  exponent : 1/2 < d
  center : U 0 = κ
  continuous : ContinuousOn U (closedBall (0 : ℂ) 1)
  analytic : ∀ z ∈ away T, AnalyticAt ℂ U z
  regular : ∀ z ∈ away T, exteriorJac U z ≠ 0
  upper : CornerControl T (d-1) (exteriorJac U)
  lower : CornerControl T (1-d) (fun z => (exteriorJac U z)⁻¹)
  arcs : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T,
    U =ᶠ[𝓝 z] (fun q => q * arcChart L T X z (q⁻¹))

theorem exteriorJac_germ (hz : z ≠ 0) (hW : DifferentiableAt ℂ W (z⁻¹))
    (h : U =ᶠ[𝓝 z] (fun q => q * W (q⁻¹))) :
    exteriorJac U z = deriv W (z⁻¹) := by
  have hd := (hasDerivAt_id' z).mul (hW.hasDerivAt.comp z (hasDerivAt_inv hz))
  rw [exteriorJac, h.eq_of_nhds, h.deriv_eq]
  change z * W (z⁻¹) - z * deriv ((fun q : ℂ => q) * (W ∘ fun q : ℂ => q⁻¹)) z = _
  rw [hd.deriv]
  simp only [Function.comp_apply, one_mul]
  field_simp
  ring

theorem exteriorDen_eq (hz : z ∈ away T) :
    exteriorDen T U z = exteriorJac U z * Contour.root T z := if_neg hz.2

theorem ExteriorMap.diffU (h : ExteriorMap L κ T d X U) :
    DifferentiableOn ℂ U (ball 0 1) := fun _ hz =>
  (h.analytic _ (ball_subset_away T hz)).differentiableAt.differentiableWithinAt

theorem ExteriorMap.diffV (h : ExteriorMap L κ T d X U) :
    DifferentiableOn ℂ (exteriorDen T U) (ball 0 1) := by
  have hd : DifferentiableOn ℂ (exteriorJac U) (ball 0 1) :=
    h.diffU.sub (differentiableOn_id.mul (h.diffU.deriv isOpen_ball))
  have hr : DifferentiableOn ℂ (Contour.root T) (ball 0 1) := fun _ hz =>
    (Contour.root_diff (ball_subset_away T hz)).differentiableWithinAt
  exact (hd.mul hr).congr (fun _ hz => exteriorDen_eq (ball_subset_away T hz))

theorem ExteriorMap.den_ne (h : ExteriorMap L κ T d X U) (hz : z ∈ away T) :
    exteriorDen T U z ≠ 0 := by
  rw [exteriorDen_eq hz]
  exact mul_ne_zero (h.regular _ hz) (Contour.root_ne _ _)

theorem ExteriorMap.den_zero (h : ExteriorMap L κ T d X U) : exteriorDen T U 0 = κ := by
  rw [exteriorDen_eq (ball_subset_away T (mem_ball_self zero_lt_one)), exteriorJac,
    h.center, zero_mul, sub_zero, Contour.root_zero, mul_one]

theorem ExteriorMap.reciprocal (h : ExteriorMap L κ T d X U) :
    CornerControl T (1/2-d) (fun z => (exteriorDen T U z)⁻¹) := by
  have hc := Contour.control_mul h.lower (Contour.control_inv_root T)
  rw [show 1-d + -(1/2) = 1/2-d by ring] at hc
  apply hc.congr
  intro z hz
  dsimp only
  rw [exteriorDen_eq hz, mul_inv_rev, mul_comm]

theorem ExteriorMap.den_control (h : ExteriorMap L κ T d X U) :
    CornerControl T (d-1/2) (exteriorDen T U) := by
  have hr : CornerControl T (1/2) (Contour.root T) := by
    refine ⟨fun _ hz => (Contour.root_diff hz).continuousAt.continuousWithinAt, fun _ _ => ⟨1, ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Contour.root_norm hz, Real.sqrt_eq_rpow, one_mul]
  have hc := Contour.control_mul h.upper hr
  rw [show d-1 + 1/2 = d-1/2 by ring] at hc
  exact hc.congr (fun _ hz => exteriorDen_eq hz)

theorem ExteriorMap.den_continuous (h : ExteriorMap L κ T d X U) :
    ContinuousOn (exteriorDen T U) (closedBall (0 : ℂ) 1) := by
  obtain ⟨C, _, hb⟩ := h.den_control.bound
  have hp := sub_pos.mpr h.exponent
  intro x hx
  by_cases hc : x ∈ corners T
  · have hd : Tendsto (fun y => ‖diskFactor T y‖) (𝓝[closedBall (0 : ℂ) 1] x) (𝓝 0) := by
      simpa only [diskFactor_eq_zero.mpr hc, norm_zero] using
        ((diskFactor_cont T).norm.continuousWithinAt (x := x) (s := closedBall (0 : ℂ) 1)).tendsto
    have ht := (hd.rpow_const_nhds_zero hp).const_mul C
    rw [mul_zero] at ht
    rw [ContinuousWithinAt, show exteriorDen T U x = 0 from if_pos hc]
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_cases hy' : y ∈ corners T
    · rw [show exteriorDen T U y = 0 from if_pos hy', norm_zero,
        diskFactor_eq_zero.mpr hy', norm_zero, Real.zero_rpow hp.ne', mul_zero]
    · exact hb _ ⟨hy, hy'⟩
  · apply (h.den_control.1 x ⟨hx, hc⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((diskFactor_cont T).continuousAt.eventually_ne (mt diskFactor_eq_zero.mp hc))] with y hy hn
    exact ⟨hy, mt diskFactor_eq_zero.mpr hn⟩

theorem ExteriorMap.boundary (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (hz : z ∈ sphere (0 : ℂ) 1 \ corners T) :
    U z / z = arcChart L T X z (conj z) ∧
    exteriorDen T U z = deriv (arcChart L T X z) (conj z) * Contour.root T z := by
  have h1 := mem_sphere_zero_iff_norm.mp hz.1
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (h1.trans_ne one_ne_zero)
  have hz' : z ∈ away T := ⟨sphere_subset_closedBall hz.1, hz.2⟩
  have hi : z⁻¹ ∈ away T := by rw [Complex.inv_eq_conj h1]; exact Contour.conj_away hz'
  have ha := hx.analytic _ hi
  have hd : DifferentiableAt ℂ (arcChart L T X z) (z⁻¹) := by
    unfold arcChart
    split
    · exact ha.differentiableAt
    · exact (analyticAt_const.mul ha).cexp.differentiableAt
  obtain ⟨hu, hv⟩ := And.intro (h.arcs _ hz).eq_of_nhds (exteriorJac_germ hn hd (h.arcs _ hz))
  rw [hu, mul_div_cancel_left₀ _ hn, exteriorDen_eq hz', hv, Complex.inv_eq_conj h1]
  exact ⟨rfl, rfl⟩

theorem ExteriorMap.left (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (ht : t ∈ Ioo T (2*π-T)) :
    let z := circleMap 0 1 t
    U z / z = X (conj z) ∧ exteriorDen T U z = deriv X (conj z) * Contour.root T z := by
  have hz := h.boundary hx ⟨circleMap_mem_sphere 0 zero_le_one t, (Contour.left_away hx.angle ht).2⟩
  simpa only [arcChart, circleMap_zero_re, one_mul, if_pos (Contour.left_cos hx.angle ht)] using hz

theorem ExteriorMap.right (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (ht : t ∈ Ioo (-T) T) :
    let z := circleMap 0 1 t
    U z / z = image L X (conj z) ∧
      exteriorDen T U z = deriv (image L X) (conj z) * Contour.root T z := by
  have hz := h.boundary hx ⟨circleMap_mem_sphere 0 zero_le_one t, (Contour.right_away hx.angle ht).2⟩
  simpa only [arcChart, circleMap_zero_re, one_mul, if_neg (Contour.right_cos hx.angle ht).not_gt]
    using hz

theorem ExteriorMap.geometry (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X) :
    ExteriorGeometry L κ T d X U (exteriorDen T U) := by
  refine ⟨h.exponent.le, h.center, h.den_zero, h.continuous,
    h.den_continuous.mono (fun _ hz => hz.1), h.diffU, h.diffV,
    fun _ hz => h.den_ne (ball_subset_away T hz), ?_, h.reciprocal.2⟩
  intro z hz
  have h1 := mem_sphere_zero_iff_norm.mp hz.1
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (h1.trans_ne one_ne_zero)
  obtain ⟨hu, hv⟩ := h.boundary hx hz
  have ha : ArcMatch T (arcChart L T X z) U (exteriorDen T U) z := by
    rw [div_eq_iff hn] at hu
    refine ⟨by rw [Complex.inv_eq_conj h1, hu, mul_comm], ?_⟩
    rw [hv, norm_mul, mul_pow, Complex.inv_eq_conj h1, Contour.factor_norm_conj,
      ← Contour.root_sq (show z ∈ away T from ⟨sphere_subset_closedBall hz.1, hz.2⟩), norm_pow]
  unfold arcChart at ha
  split at ha
  · exact Or.inl ha
  · exact Or.inr ha

theorem ExteriorMap.radialTrace (h : ExteriorMap L κ T d X U)
    (hx : DiskGeometry T d X) (hL : 0 < L) :
    RadialTrace L κ T X U (exteriorDen T U) :=
  (h.geometry hx).radialTrace hx hL

end TetrationEnergy.Single
