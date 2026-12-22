import TetrationEnergy.Single.Montel.MontelExteriorMap
import Mathlib.Analysis.Normed.Module.Connected

/-!
The two-sided comparison with distance in the corner expansion gives
the weighted estimates on the disk. On each open arc, equality of values
of the two charts suffices to identify their derivatives.
-/

noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {T p d L κ : ℝ} {X U F : ℂ → ℂ} {a z : ℂ}

/-- Comparison of the norm with a power of distance at each corner.
The constants are local to a corner and independent of the approach. -/
def CornerPower (T p : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ a ∈ corners T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z in 𝓝[away T] a,
    c * ‖z-a‖^p ≤ ‖F z‖ ∧ ‖F z‖ ≤ C * ‖z-a‖^p

theorem other_corner (hT : T ∈ Ioo (0 : ℝ) π) (ha : a ∈ corners T) :
    ∃ b ∈ corners T, a ≠ b ∧ ∀ z, diskFactor T z = (z-a)*(z-b) := by
  have hn : circleMap 0 1 T ≠ circleMap 0 1 (-T) := by
    intro he
    have hi := congrArg Complex.im he
    rw [circleMap_zero_im, circleMap_zero_im, sin_neg] at hi
    linarith [sin_pos_of_pos_of_lt_pi hT.1 hT.2]
  rcases ha with rfl | ha
  · exact ⟨_, by simp [corners], hn, fun _ => rfl⟩
  · rw [Set.mem_singleton_iff.mp ha]
    exact ⟨_, by simp [corners], hn.symm, fun _ => mul_comm _ _⟩

theorem CornerPower.upper (h : CornerPower T p F) (hT : T ∈ Ioo (0 : ℝ) π)
    (hc : ContinuousOn F (away T)) : CornerControl T p F := by
  refine ⟨hc, fun a ha => ?_⟩
  obtain ⟨b, hb, hn, he⟩ := other_corner hT ha
  obtain ⟨c, C, _, hC, hu⟩ := h a ha
  have ht : ContinuousAt (fun z => ‖z-b‖^(-p)) a :=
    (continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  have hbnd : ∀ᶠ z in 𝓝[away T] a, ‖z-b‖^(-p) < ‖a-b‖^(-p) + 1 :=
    ht.continuousWithinAt.eventually (gt_mem_nhds (by dsimp; linarith))
  refine ⟨C * (‖a-b‖^(-p) + 1), ?_⟩
  filter_upwards [hbnd, hu, self_mem_nhdsWithin] with z hz hz' hm
  have hne : z ≠ b := fun e => hm.2 (e.symm ▸ hb)
  have hp : 0 < ‖z-b‖ ^ p := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) _
  have heq : ‖z-b‖^(-p) * ‖diskFactor T z‖^p = ‖z-a‖^p := by
    rw [he, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg
      (norm_nonneg _), mul_comm (‖z-a‖^p), ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  apply hz'.2.trans
  rw [mul_assoc, ← heq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz.le (by positivity)) hC.le

theorem CornerPower.inv (h : CornerPower T p F) :
    CornerPower T (-p) (fun z => (F z)⁻¹) := by
  intro a ha
  obtain ⟨c, C, hc, hC, hu⟩ := h a ha
  refine ⟨C⁻¹, c⁻¹, by positivity, by positivity, ?_⟩
  filter_upwards [hu, self_mem_nhdsWithin] with z hz hm
  have hne : z ≠ a := fun e => hm.2 (e.symm ▸ ha)
  have hp : 0 < ‖z-a‖^p := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) _
  rw [norm_inv, Real.rpow_neg (norm_nonneg _), ← mul_inv, ← mul_inv]
  exact ⟨inv_anti₀ (lt_of_lt_of_le (mul_pos hc hp) hz.1) hz.2, inv_anti₀ (mul_pos hc hp) hz.1⟩

theorem DiskGeometry.of_power (hT : T ∈ Ioo (0 : ℝ) π) (hd : d < 1)
    (hc : ContinuousOn X (closedBall (0 : ℂ) 1)) (h0 : X 0 = 0)
    (ha : ∀ z ∈ away T, AnalyticAt ℂ X z) (hn : ∀ z ∈ away T, deriv X z ≠ 0)
    (hp : CornerPower T (d-1) (deriv X)) : DiskGeometry T d X := by
  have h := hp.inv.upper hT (fun z hz =>
    ((ha z hz).deriv.continuousAt.inv₀ (hn z hz)).continuousWithinAt)
  rw [neg_sub] at h
  exact ⟨hT, hd, hc, h0, ha, hn, h.2⟩

private theorem arcChart_locally_constant (L : ℝ) (X : ℂ → ℂ)
    (hz : z ∈ sphere (0 : ℂ) 1 \ corners T) :
    ∀ᶠ q in 𝓝 z, arcChart L T X q = arcChart L T X z := by
  have hn : z.re ≠ cos T := by
    have hm : z ∈ range (circleMap 0 1) := by rw [range_circleMap, abs_one]; exact hz.1
    obtain ⟨t, rfl⟩ := hm
    rw [circleMap_zero_re, one_mul]
    intro he
    apply hz.2
    rw [← diskFactor_eq_zero, Contour.factor_circle, he]
    simp
  rcases lt_or_gt_of_ne hn with hl | hr
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hl)] with q hq
    exact (if_pos hq).trans (if_pos hl).symm
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hr)] with q hq
    exact (if_neg (not_lt.mpr hq.le)).trans (if_neg (not_lt.mpr hr.le)).symm

/-- The two open arc identities extend from the circle by the identity theorem. -/
theorem arc_germ_of_values (hX : DiskGeometry T d X) (hu : ∀ z ∈ away T, AnalyticAt ℂ U z)
    (harc : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T, U z = z * arcChart L T X z (conj z))
    (hz : z ∈ sphere (0 : ℂ) 1 \ corners T) :
    U =ᶠ[𝓝 z] (fun q => q * arcChart L T X z (q⁻¹)) := by
  have h1 := mem_sphere_zero_iff_norm.mp hz.1
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (h1.trans_ne one_ne_zero)
  have hz' : z ∈ away T := ⟨sphere_subset_closedBall hz.1, hz.2⟩
  have hi : z⁻¹ ∈ away T := by rw [Complex.inv_eq_conj h1]; exact Contour.conj_away hz'
  have ha : AnalyticAt ℂ (arcChart L T X z) (z⁻¹) := by
    unfold arcChart
    split
    · exact hX.analytic _ hi
    · exact (analyticAt_const.mul (hX.analytic _ hi)).cexp
  have hb : AnalyticAt ℂ (fun q => q * arcChart L T X z (q⁻¹)) z :=
    analyticAt_id.mul (ha.comp (analyticAt_id.inv hn))
  apply ((hu _ hz').frequently_eq_iff_eventually_eq hb).mp
  have hnt : (sphere (0 : ℂ) 1).Nontrivial := ⟨1, by simp, -1, by simp, by norm_num⟩
  have hf : ∃ᶠ q in 𝓝[≠] z, q ∈ sphere (0 : ℂ) 1 :=
    frequently_mem_iff_neBot.mpr
      ((isPreconnected_sphere (by simp) 0 1).preperfect_of_nontrivial hnt z hz.1)
  apply hf.mp
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [arcChart_locally_constant L X hz,
    (diskFactor_cont T).continuousAt.eventually_ne (mt diskFactor_eq_zero.mp hz.2)] with q he hne hq
  rw [harc _ ⟨hq, mt diskFactor_eq_zero.mpr hne⟩, he,
    Complex.inv_eq_conj (mem_sphere_zero_iff_norm.mp hq)]

theorem ExteriorMap.of_power (hx : DiskGeometry T d X) (hd : 1/2 < d)
    (h0 : U 0 = κ) (hc : ContinuousOn U (closedBall (0 : ℂ) 1))
    (ha : ∀ z ∈ away T, AnalyticAt ℂ U z)
    (hn : ∀ z ∈ away T, exteriorJac U z ≠ 0)
    (hp : CornerPower T (d-1) (exteriorJac U))
    (harc : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T, U z = z * arcChart L T X z (conj z)) :
    ExteriorMap L κ T d X U := by
  have hj : ContinuousOn (exteriorJac U) (away T) := fun z hz =>
    ((ha z hz).continuousAt.sub (continuousAt_id.mul (ha z hz).deriv.continuousAt)).continuousWithinAt
  have hh := hp.inv.upper hx.angle (hj.inv₀ hn)
  rw [neg_sub] at hh
  exact ⟨hd, h0, hc, ha, hn, hp.upper hx.angle hj, hh, fun _ hz =>
    arc_germ_of_values hx ha harc hz⟩

theorem ExteriorMap.coefficient_bound (h : ExteriorMap L κ T d X U)
    (hx : DiskGeometry T d X) (hL : 0 < L) (hk : 0 < κ) (n : ℕ) :
    κ^n * |(polyData n L).coeff (Fin.last n)| ≤ traceGauge L T X n (polyData n L) :=
  (h.geometry hx).coefficient_bound hx hL hk n

end TetrationEnergy.Single
