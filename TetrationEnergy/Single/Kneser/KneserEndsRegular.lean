import TetrationEnergy.Single.KneserLimit
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Reflection and regularity up to both arcs

Uniqueness on the physical fundamental domain gives uniqueness of germs
at every one of its points. This includes both edges, since each finite
point is accumulated by the image of a horizontal line in the strip.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate
variable {L : ℝ} {A B : ℂ → ℂ} {z : ℂ}

theorem Orbit.conj_fundamental (hz : z ∈ fundamental L) : conj z ∈ fundamental L := by
  refine ⟨by rw [conj_re]; exact hz.1,by rw [norm_conj]; exact hz.2.1,?_,?_⟩
  · intro he
    exact hz.2.2.2 (by rw [← he,conj_conj])
  intro he
  exact hz.2.2.1 (by rw [← conj_conj z,he,conj_conj])

theorem Orbit.conj_fundamental_tendsto (L : ℝ) (z : ℂ) :
    Tendsto (conj : ℂ → ℂ) (𝓝[fundamental L] (conj z)) (𝓝[fundamental L] z) := by
  have hc := continuous_conj.continuousAt (x := conj z)
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using hc.continuousWithinAt.tendsto (s := fundamental L),
    by filter_upwards [self_mem_nhdsWithin] with w hw using conj_fundamental hw⟩

theorem Orbit.fundamental_frequently (h : Certificate L) (hz : z ∈ fundamental L) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ fundamental L := by
  obtain ⟨u,hu,rfl⟩ := (fundamental_bijective h).surjOn hz
  have he : ∀ t : ℝ, u + t ∈ core L := by
    intro t
    simpa [core,Warp.closedFlat] using hu
  have hc : Tendsto (fun t : ℝ => u + t) (𝓝[≠] 0) (𝓝 u) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.const_add u
  have ht : Tendsto (fun t : ℝ => J₀ L (u + t)) (𝓝[≠] 0) (𝓝[≠] (J₀ L u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Maps.J_analytic L
      (zone_chart (core_zone h hu)).ne).continuousAt.tendsto.comp hc,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro hh
    have hz' := (fundamental_bijective h).injOn (he t) hu hh
    exact ht (ofReal_eq_zero.mp (add_eq_left.mp hz'))
  exact ht.frequently (Eventually.of_forall (fun t =>
    (fundamental_bijective h).mapsTo (he t))).frequently

namespace IsKneserAbel
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem germ_eq (r : IsKneserAbel L B) (hz : z ∈ fundamental L) :
    A =ᶠ[𝓝 z] B :=
  ((q.analytic _ hz).frequently_eq_iff_eventually_eq (r.analytic _ hz)).mp
    ((fundamental_frequently h hz).mono fun _ hw => q.unique h r hw)

theorem reflect (hz : z ∈ fundamental L) : A (conj z) = conj (A z) := by
  obtain ⟨u,hu⟩ := Weld.inside_exists h
  have p := inside_sewing h hu
  have he := q.unique h (p.kneser h)
  rw [he (conj_fundamental hz),he hz,p.coreAbel_reflect h hz]

theorem deriv_reflect (hz : z ∈ fundamental L) : deriv A (conj z) = conj (deriv A z) := by
  have ha : AnalyticAt ℂ (conj ∘ A ∘ conj) (conj z) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hc := continuous_conj.continuousAt (x := conj z)
    rw [ContinuousAt,conj_conj] at hc
    filter_upwards [hc.eventually (q.analytic _ hz).eventually_analyticAt] with w hw
    exact differentiableAt_conj_conj_iff.mpr hw.differentiableAt
  have hg : A =ᶠ[𝓝 (conj z)] conj ∘ A ∘ conj :=
    ((q.analytic _ (conj_fundamental hz)).frequently_eq_iff_eventually_eq ha).mp
      ((fundamental_frequently h (conj_fundamental hz)).mono fun w hw => by
        simp only [Function.comp_apply,q.reflect h hw,conj_conj])
  simpa only [deriv_conj_conj,Function.comp_apply,conj_conj] using hg.deriv_eq

theorem deriv_ne_zero (hz : z ∈ fundamental L) : deriv A z ≠ 0 := by
  obtain ⟨u,hu⟩ := Weld.inside_exists h
  have p := inside_sewing h hu
  exact (q.germ_eq h (p.kneser h) hz).deriv_eq.trans_ne (p.coreAbel_regular h hz).2

end IsKneserAbel
end TetrationEnergy.Single
