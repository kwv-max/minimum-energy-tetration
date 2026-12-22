import TetrationEnergy.Single.Kneser.KneserSlope
import TetrationEnergy.Single.Kneser.KneserExistence

/-! A weaker, purely physical Abel criterion. We do not assume
surjectivity modulo integer translation, a boundary derivative, or
analyticity in a larger domain. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real

/-- Holomorphy in the interior, continuous injective boundary values,
the Abel equation on the common domain and the normalization at 1. -/
structure UnivalentAbel (L : ℝ) (A : ℂ → ℂ) : Prop where
  continuous : ContinuousOn A (fundamental L)
  holo : DifferentiableOn ℂ A (interior (fundamental L))
  injective : InjOn A (fundamental L)
  step : ∀ z ∈ fundamental L, exp ((L:ℂ)*z) ∈ fundamental L →
    A (exp ((L:ℂ)*z)) = A z + 1
  normalized : A 1 = 0

variable {L : ℝ} {A B : ℂ → ℂ}

theorem IsKneserAbel.univalent (q : IsKneserAbel L A) (h : Certificate L) :
    UnivalentAbel L A :=
  ⟨q.analytic.continuousOn,fun _ hx =>
    (q.analytic _ (interior_subset hx)).differentiableAt.differentiableWithinAt,
    q.injective h,q.step,q.normalized⟩

theorem Orbit.J_interior (h : Certificate L) {z : ℂ} (hz : z ∈ Warp.flat 0 (θ L)) :
    J₀ L z ∈ interior (fundamental L) := by
  have hm := zone_chart (core_zone h (Warp.flat_subset _ _ hz))
  rw [mem_interior_iff_mem_nhds,
    ← (Maps.J_analytic _ hm.ne).hasStrictDerivAt.map_nhds_eq (Maps.J_regular h hm.ne)]
  change J₀ L ⁻¹' fundamental L ∈ 𝓝 z
  exact mem_of_superset ((Warp.flat_open _ _).mem_nhds hz) (fun _ hv =>
    (fundamental_bijective h).mapsTo (Warp.flat_subset _ _ hv))

namespace UnivalentAbel
variable (q : UnivalentAbel L A) (h : Certificate L)

def pull (L : ℝ) (A : ℂ → ℂ) (z : ℂ) := period * A (J₀ L z)

include q h

theorem pull_continuous : ContinuousOn (pull L A) (core L) := by
  have hj : ContinuousOn (J₀ L) (core L) :=
    fun _ hz => (Maps.J_analytic L (zone_chart (core_zone h hz)).ne).continuousAt.continuousWithinAt
  exact continuousOn_const.mul (q.continuous.comp hj (fundamental_bijective h).mapsTo)

theorem pull_holomorphic : DifferentiableOn ℂ (pull L A) (Warp.flat 0 (θ L)) := by
  have hj : DifferentiableOn ℂ (J₀ L) (Warp.flat 0 (θ L)) := fun _ hz =>
    (Maps.J_analytic L (zone_chart (core_zone h
      (Warp.flat_subset _ _ hz))).ne).differentiableAt.differentiableWithinAt
  exact (differentiableOn_const period).mul (q.holo.comp hj fun _ hz => J_interior h hz)

theorem pull_injective : InjOn (pull L A) (core L) := by
  intro z hz w hw he
  have hb := fundamental_bijective h
  exact hb.injOn hz hw (q.injective (hb.mapsTo hz) (hb.mapsTo hw) (mul_left_cancel₀ period_ne he))

theorem pull_step (t : ℝ) : pull L A (advance L t) = pull L A t + period := by
  have he : exp ((L:ℂ)*J₀ L t) = J₀ L (advance L t) := by
    rw [advance_real h,h.seam_identity]
  have hh := q.step _ ((fundamental_bijective h).mapsTo (half_core L (real_half h t)))
    (by rw [he]; exact (fundamental_bijective h).mapsTo (real_advanced h t))
  rw [pull,pull,← he,hh,mul_add,mul_one]

theorem agrees_of_low (r : IsKneserAbel L B)
    (hd : ∀ z ∈ half L, DifferentiableAt ℂ (low L (pull L A)) z) :
    EqOn A B (fundamental L) := by
  obtain ⟨u,p⟩ := Weld.inside_exists h
  obtain ⟨F,hF,he⟩ := change_of_injective h p hd (q.pull_step h) (q.pull_injective h)
  obtain ⟨w,hw,h₁⟩ := (fundamental_bijective h).surjOn (one_fundamental h)
  have hf {z : ℂ} (hz : z ∈ core L) :
      period * A (J₀ L z) = F 0 + Weld.ψ L u z :=
    (he z hz).symm.trans (hF.translation _)
  have hw' := hf hw
  rw [h₁,q.normalized,mul_zero] at hw'
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (fundamental_bijective h).surjOn hx
  rw [r.normalized_eq h (inside_sewing h p) hz hw h₁,eq_div_iff period_ne,mul_comm,hf hz]
  linear_combination -hw'

end UnivalentAbel
end TetrationEnergy.Single
