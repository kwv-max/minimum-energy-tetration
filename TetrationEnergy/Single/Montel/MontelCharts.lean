import TetrationEnergy.Single.Montel.MontelWeld
import TetrationEnergy.Single.Montel.MontelLinear
import TetrationEnergy.Single.Fixed.FixedGeometry

/-!
# Geometric input for the disk compactness and exterior estimates

The upper endpoint is the certified principal fixed point and the lower
one its conjugate. The multiplier and exponent are computed from that
certificate. No corner expansion, derivative bound, integral, or limit
of the polynomial fields is part of the chart hypotheses.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {L κ T : ℝ} {X U : ℂ → ℂ} {a z : ℂ}

namespace Corner

theorem multiplier_upper (hc : Fixed.Certificate L) (ha : 0 < a.im) :
    multiplier a (Fixed.β L) = (L : ℂ) * Fixed.P L := by
  rw [multiplier, phase, if_pos ha, ← hc.root.exp_lambda]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  unfold Fixed.β
  field_simp
  ring

theorem multiplier_lower (hc : Fixed.Certificate L) (ha : a.im < 0) :
    multiplier a (conj (Fixed.β L)) = (L : ℂ) * conj (Fixed.P L) := by
  have he : multiplier a (conj (Fixed.β L)) = conj (multiplier (conj a) (Fixed.β L)) := by
    have h : 0 < (conj a).im := by simpa using ha
    simp only [multiplier, phase, if_pos h, if_neg ha.not_gt, ← Complex.exp_conj, map_neg,
      map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  rw [he, multiplier_upper hc (by simpa using ha), map_mul, Complex.conj_ofReal]

theorem inv_corner (ha : a ∈ corners T) : a⁻¹ ∈ corners T := by
  rw [Complex.inv_eq_conj (norm_eq_one_of_corner ha)]
  rcases ha with rfl | h
  · simp [corners, conj_circleMap_zero]
  · rw [Set.mem_singleton_iff.mp h]
    simp [corners, conj_circleMap_zero]

theorem real_corner (ha : a ∈ corners T) : a.re = cos T := by
  rcases ha with rfl | h
  · simp [circleMap_zero_re]
  · rw [Set.mem_singleton_iff.mp h]
    simp [circleMap_zero_re]

theorem side_of_chart (hT : T ∈ Ioo (0 : ℝ) π) (ha : a ∈ corners T)
    (hc : ContinuousOn X (closedBall (0 : ℂ) 1))
    (hx : ∀ z ∈ away T, AnalyticAt ℂ X z) : Side a X := by
  refine ⟨hc _ (mem_closedBall_zero_iff.mpr (norm_eq_one_of_corner ha).le), ?_⟩
  obtain ⟨b, _, hn, he⟩ := other_corner hT ha
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuousAt_id.eventually_ne hn)] with z hz hn' hm
  refine hx z ⟨mem_closedBall_zero_iff.mpr hm, ?_⟩
  rw [← diskFactor_eq_zero, he]
  exact mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hn')

theorem Side.div_id (h : Side a U) (ha : a ≠ 0) : Side a (fun z => U z / z) := by
  refine ⟨h.continuous.div continuousWithinAt_id ha, ?_⟩
  filter_upwards [h.analytic, mem_nhdsWithin_of_mem_nhds
    (continuousAt_id.eventually_ne ha)] with z hz hn hm
  exact (hz hm).div analyticAt_id hn

end Corner

/-- The two reflected charts before the corner analysis. At the corners
it suffices to exhibit an interior sequence with at least linear separation. -/
structure WeldedCharts (L κ T : ℝ) (X U : ℂ → ℂ) : Prop where
  angle : T ∈ Ioo (0 : ℝ) π
  center : X 0 = 0
  capacity : U 0 = κ
  continuousX : ContinuousOn X (closedBall (0 : ℂ) 1)
  continuousU : ContinuousOn U (closedBall (0 : ℂ) 1)
  analyticX : ∀ z ∈ away T, AnalyticAt ℂ X z
  analyticU : ∀ z ∈ away T, AnalyticAt ℂ U z
  regularX : ∀ z ∈ away T, deriv X z ≠ 0
  regularU : ∀ z ∈ away T, exteriorJac U z ≠ 0
  upper : X (circleMap 0 1 T) = Fixed.P L
  lower : X (circleMap 0 1 (-T)) = conj (Fixed.P L)
  arcs : ∀ z ∈ sphere (0 : ℂ) 1, U z = z * arcChart L T X z (conj z)
  separation : ∀ a ∈ corners T, ∃ᶠ z in 𝓝[ball (0 : ℂ) 1] a, ‖z-a‖ ≤ ‖X z-X a‖

namespace WeldedCharts
open Corner

theorem exterior_side (h : WeldedCharts L κ T X U) (ha : a ∈ corners T) :
    Side a (fun z => U z / z) :=
  (side_of_chart h.angle ha h.continuousU h.analyticU).div_id
    (norm_ne_zero_iff.mp ((norm_eq_one_of_corner ha).trans_ne one_ne_zero))

theorem boundary (h : WeldedCharts L κ T X U) (hz : ‖z‖ = 1) :
    U z⁻¹ / z⁻¹ = arcChart L T X z z := by
  have hn : conj z ≠ 0 := norm_ne_zero_iff.mp
    ((Complex.norm_conj z).trans_ne (hz.trans_ne one_ne_zero))
  have hm : conj z ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr ((Complex.norm_conj z).trans hz)
  rw [Complex.inv_eq_conj hz, h.arcs _ hm, Complex.conj_conj, mul_div_cancel_left₀ _ hn]
  simp only [arcChart, Complex.conj_re]

private theorem endpoint_data (h : WeldedCharts L κ T X U)
    (hc : Fixed.Certificate L) (ha : a ∈ corners T) :
    a.im ≠ 0 ∧ Complex.exp ((L : ℂ)*X a) = X a ∧ 1 < ‖(L : ℂ)*X a‖ ∧
    ∃ b : ℂ, b.re = (Fixed.β L).re ∧ multiplier a b = (L : ℂ)*X a := by
  have hp := sin_pos_of_pos_of_lt_pi h.angle.1 h.angle.2
  rcases ha with rfl | he
  · have hi : 0 < (circleMap 0 1 T).im := by rwa [circleMap_zero_im, one_mul]
    rw [h.upper]
    exact ⟨hi.ne', hc.root.fixed, hc.multiplier, _, rfl, multiplier_upper hc hi⟩
  · rw [Set.mem_singleton_iff.mp he, h.lower]
    have hi : (circleMap 0 1 (-T)).im < 0 := by
      rw [circleMap_zero_im, one_mul, sin_neg]
      exact neg_neg_of_pos hp
    refine ⟨hi.ne, ?_, ?_, conj (Fixed.β L), Complex.conj_re _, multiplier_lower hc hi⟩
    · simpa [← Complex.exp_conj] using congrArg (conj : ℂ → ℂ) hc.root.fixed
    · rw [norm_mul, Complex.norm_conj, ← norm_mul]
      exact hc.multiplier

theorem linearized_at (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L)
    (ha : a ∈ corners T) {b : ℂ} (hb : b.re = (Fixed.β L).re)
    (hm : multiplier a b = (L : ℂ)*X a) :
    ∃ ξ : ℂ → ℂ, Welding a b X (fun z => U z / z) ξ ∧
      ∀ᶠ z in 𝓝 (X a), ξ (Complex.exp ((L : ℂ)*z)) = (L : ℂ)*X a * ξ z := by
  obtain ⟨hi, hfix, hrep, _⟩ := h.endpoint_data hc ha
  let f := fun z : ℂ => Complex.exp ((L : ℂ)*z)
  have hf : AnalyticAt ℂ f (X a) := (analyticAt_const.mul analyticAt_id).cexp
  have hd : deriv f (X a) = (L : ℂ) * X a := by
    have hh := (((hasDerivAt_id' (X a)).const_mul (L : ℂ)).cexp).deriv
    exact hh.trans (by rw [hfix, mul_one, mul_comm])
  obtain ⟨ξ, hξ, hξ0, hξ', he⟩ := Koenigs.repelling hf hfix hd hrep
  have heq : U a⁻¹ / a⁻¹ = X a := by
    rw [h.boundary (norm_eq_one_of_corner ha), arcChart, real_corner ha, if_neg (lt_irrefl _)]
    exact hfix
  have hs := side_of_chart h.angle ha h.continuousX h.analyticX
  have hw : Welding a b X (fun z => U z / z) ξ := by
    refine ⟨norm_eq_one_of_corner ha, hi, ?_, hs, h.exterior_side (inv_corner ha),
      heq, hξ, hξ0, hξ'.trans_ne one_ne_zero, ?_, h.separation _ ha⟩
    · rw [hb]
      exact ⟨by linarith [hc.d.1], by linarith [hc.d.2]⟩
    · have ht := eventually_nhdsWithin_iff.mp (hs.continuous.eventually he)
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [h.boundary hz', arcChart, real_corner ha, hm]
      split
      · exact (one_mul _).symm
      · exact hz (mem_closedBall_zero_iff.mpr hz'.le)
  exact ⟨ξ, hw, he⟩

theorem expansion_at (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L)
    (ha : a ∈ corners T) : CornerFormAt a (Fixed.β L).re X ∧
      CornerFormAt a⁻¹ (Fixed.β L).re (fun z => U z / z) := by
  obtain ⟨_, _, _, b, hb, hm⟩ := h.endpoint_data hc ha
  obtain ⟨_, hw, _⟩ := h.linearized_at hc ha hb hm
  rw [← hb]
  exact hw.expansions

theorem expansions (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L) :
    CornerExpansion T (Fixed.β L).re X ∧
      CornerExpansion T (Fixed.β L).re (fun z => U z / z) := by
  refine ⟨fun _ ha => (h.expansion_at hc ha).1, fun _ ha => ?_⟩
  simpa only [inv_inv] using (h.expansion_at hc (inv_corner ha)).2

/-- Both charts, with the precise certified exponent. -/
theorem geometry (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L) :
    DiskGeometry T (Fixed.β L).re X ∧ ExteriorMap L κ T (Fixed.β L).re X U := by
  obtain ⟨hx, hu⟩ := h.expansions hc
  have hd := DiskGeometry.of_expansion h.angle
    (show (Fixed.β L).re ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hc.d.1], by linarith [hc.d.2]⟩)
    h.continuousX h.center h.analyticX h.regularX hx
  exact ⟨hd, ExteriorMap.of_expansion hd (by linarith [hc.d.1]) h.capacity h.continuousU
    h.analyticU h.regularU hu (fun _ hz => h.arcs _ hz.1)⟩

theorem traces (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L) :
    DiskTrace L T X ∧ RadialTrace L κ T X U (exteriorDen T U) := by
  obtain ⟨hx, hu⟩ := h.geometry hc
  exact ⟨hx.diskTrace hc.root.Lpos, hu.radialTrace hx hc.root.Lpos⟩

theorem coefficient_bound (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L)
    (hk : 0 < κ) (n : ℕ) :
    κ^n * |(polyData n L).coeff (Fin.last n)| ≤ traceGauge L T X n (polyData n L) := by
  obtain ⟨hx, hu⟩ := h.geometry hc
  exact hu.coefficient_bound hx hc.root.Lpos hk n

end WeldedCharts
end TetrationEnergy.Single
