import TetrationEnergy.Single.Conformal.EdgeMorera
import TetrationEnergy.Single.Orbit.OrbitCollar

/-! Continuation of the Abel coordinate from continuous boundary data.
On the lower side of the real line, the next iterate lands inside the
open strip. The two formulas agree on the line by the boundary equation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Filter Topology Fixed Warp

variable {L : ℝ} {q : ℂ → ℂ} {z : ℂ}

/-- An open neighborhood of the half-open strip. Every point below the
real line in this set reaches the open strip in a single step. -/
private def edgeSet (L : ℝ) := {z ∈ basin L | 0 < (advance L z).im}

private theorem edge_open (h : Certificate L) : IsOpen (edgeSet L) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc := (advance_deriv h (basin_zone h hz.1)).hasDerivAt.continuousAt
  filter_upwards [(basin_open L).eventually_mem hz.1,
    (continuous_im.continuousAt.comp hc).eventually (lt_mem_nhds hz.2)]
    with w hw hw' using ⟨hw, hw'⟩

private theorem half_edge (h : Certificate L) : half L ⊆ edgeSet L := by
  intro z hz
  have hb := half_basin L hz
  exact ⟨hb, h.root.angle.1.trans_le (advance_above h (basin_zone h hb) hz.1)⟩

private theorem low_inside (h : Certificate L) (hd : DifferentiableOn ℂ q (flat 0 (θ L)))
    (hz : z ∈ flat 0 (θ L)) : DifferentiableAt ℂ (low L q) z := by
  apply (hd.differentiableAt ((flat_open _ _).mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [(flat_open _ _).eventually_mem hz] with w hw
  exact low_self h q ⟨hw.1.le, hw.2⟩

private theorem low_off_edge (h : Certificate L) (hd : DifferentiableOn ℂ q (flat 0 (θ L)))
    (z : ℂ) (hz : z ∈ edgeSet L) (hne : z.im ≠ 0) : DifferentiableAt ℂ (low L q) z := by
  rcases hne.lt_or_gt with hn | hp
  · have hm : advance L z ∈ flat 0 (θ L) := ⟨hz.2, advance_below h (basin_zone h hz.1) hn⟩
    exact (Sewing.low_deriv_step h hz.1 hn (low_inside h hd hm)).differentiableAt
  · exact low_inside h hd ⟨hp, hz.1.1⟩

private theorem low_continuous_real (h : Certificate L) (hc : ContinuousOn q (core L))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period) (t : ℝ) :
    ContinuousAt (low L q) (t : ℂ) := by
  have ht := real_half h t
  have ha := (advance_deriv h (basin_zone h (half_basin L ht))).hasDerivAt.continuousAt
  have h₁ : ContinuousWithinAt (low L q) (half L) (t : ℂ) :=
    ((hc _ (half_core L ht)).mono (half_core L)).congr_of_mem (fun _ hw => low_self h q hw) ht
  let B := {u ∈ basin L | u.im < 0 ∧ advance L u ∈ half L}
  have hb : ContinuousWithinAt (q ∘ advance L) B (t : ℂ) :=
    (hc _ (real_advanced h t)).comp ha.continuousWithinAt (fun _ hu => half_core L hu.2.2)
  have h₂ : ContinuousWithinAt (low L q) B (t : ℂ) := by
    apply (hb.sub (continuousWithinAt_const (b := period))).congr
    · intro u hu
      rw [low_step h q hu.1 hu.2.1, low_self h q hu.2.2]
      rfl
    · rw [low_self h q ht, Pi.sub_apply, Function.comp_apply, hs t, add_sub_cancel_right]
  apply (h₁.union h₂).continuousAt
  filter_upwards [(edge_open h).eventually_mem (half_edge h ht)] with u hu
  rcases le_or_gt 0 u.im with hp | hn
  · exact Or.inl ⟨hp, hu.1.1⟩
  · exact Or.inr ⟨hu.1, hn, ⟨hu.2.le, advance_below h (basin_zone h hu.1) hn⟩⟩

private theorem low_near (h : Certificate L) (hc : ContinuousOn q (core L))
    (hd : DifferentiableOn ℂ q (flat 0 (θ L)))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period)
    (hz : z ∈ edgeSet L) : DifferentiableAt ℂ (low L q) z := by
  have he : ContinuousOn (low L q) (edgeSet L) := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    by_cases hi : w.im = 0
    · have hr : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
      rw [hr]
      exact low_continuous_real h hc hs _
    · exact (low_off_edge h hd _ hw hi).continuousAt
  exact (horizontal_morera (edge_open h) he (low_off_edge h hd)).differentiableAt
    ((edge_open h).mem_nhds hz)

/-- Differentiability across the lower edge follows from matching continuous
values. The boundary equation is only required at real arguments. -/
theorem low_of_continuous (h : Certificate L) (hc : ContinuousOn q (core L))
    (hd : DifferentiableOn ℂ q (flat 0 (θ L)))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period)
    (z : ℂ) (hz : z ∈ half L) : DifferentiableAt ℂ (low L q) z :=
  low_near h hc hd hs (half_edge h hz)

/-- The lift agrees with the original data on the closed strip. -/
theorem lifted_eq_of_seam (h : Certificate L)
    (hs : ∀ t : ℝ, q (advance L t) = q t + period) : EqOn (lifted L q) q (core L) := by
  intro w hw
  rcases core_decompose h hw with hm | ⟨t, rfl⟩
  · exact lifted_self h q hm
  · have ht := real_half h t
    rw [lifted_advance h q (half_basin L ht), lifted_self h q ht, hs]

/-- Analytic continuation across both edges gives a uniform collar.
Above the top edge one uses the holomorphic inverse of the transition. -/
theorem lifted_analytic_of_continuous (h : Certificate L) (hc : ContinuousOn q (core L))
    (hd : DifferentiableOn ℂ q (flat 0 (θ L)))
    (hs : ∀ t : ℝ, q (advance L t) = q t + period) :
    AnalyticOnNhd ℂ (lifted L q) (collar L) := by
  refine DifferentiableOn.analyticOnNhd ?_ (flat_open _ _)
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  rcases lt_or_ge w.im (θ L) with hi | hi
  · have hb : w ∈ basin L := ⟨hi, Or.inl (by linarith only [hw.1])⟩
    have he : w ∈ edgeSet L := by
      rcases le_or_gt 0 w.im with hp | hn
      · exact half_edge h ⟨hp, hi⟩
      · exact ⟨hb, by linarith only [hw.1, advance_rise h (basin_zone h hb) hn.le]⟩
    exact (low_near h hc hd hs he).congr_of_eventuallyEq (lifted_eventually_low L q hi)
  · obtain ⟨v, hv, rfl⟩ := (collar_decompose h hw).resolve_left (fun hb => hi.not_gt hb.1)
    have hm := basin_zone h hv
    have he : v ∈ edgeSet L := ⟨hv, h.root.angle.1.trans_le hi⟩
    have hh := (low_near h hc hd hs he).hasDerivAt.comp_of_eq _
      (back_deriv h hm).hasDerivAt (back_advance h hm).symm
    apply (hh.add_const period).differentiableAt.congr_of_eventuallyEq
    rw [← (advance_deriv h hm).map_nhds_eq (h.G_deriv_ne (zone_chart hm))]
    apply eventually_map.mpr
    filter_upwards [(basin_open L).eventually_mem hv] with u hu
    rw [lifted_advance h q hu, lifted_low _ _ hu.1]
    simp only [Function.comp_apply, back_advance h (basin_zone h hu)]

end TetrationEnergy.Single.Orbit
