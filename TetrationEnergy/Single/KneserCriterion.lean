import TetrationEnergy.Single.Kneser.KneserStrip
import TetrationEnergy.Single.Geometry.LensReal
import TetrationEnergy.Single.Orbit.OrbitInside

/-! An intrinsic criterion on the fundamental lens of z ↦ exp(Lz).
The complex normalization is A(1)=0. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real

/-- Removing the circular edge leaves one representative of each orbit.
The exponential in the last field identifies precisely integer translates. -/
structure IsKneserAbel (L : ℝ) (A : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ A (fundamental L)
  normalized : A 1 = 0
  step : ∀ z ∈ fundamental L, exp ((L:ℂ)*z) ∈ fundamental L →
    A (exp ((L:ℂ)*z)) = A z + 1
  tiles : BijOn (fun z => exp (period * A z)) (J₀ L '' half L) {0}ᶜ

/-- Real analytic continuation of the normalized Abel function. -/
structure IsKneserReal (L : ℝ) (a : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ a (Icc 0 1)
  agrees : ∃ A : ℂ → ℂ, IsKneserAbel L A ∧ ∀ x ∈ Icc (m L) 1, A x = (a x : ℂ)

variable {L : ℝ} {ψ D A B : ℂ → ℂ} {a b : ℝ → ℝ}

namespace IsKneserAbel
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem jump (t : ℝ) : A (J₀ L (advance L t)) = A (J₀ L t) + 1 := by
  have he : exp ((L:ℂ)*J₀ L t) = J₀ L (advance L t) := by
    rw [advance_real h,h.seam_identity]
  rw [← he]
  apply q.step _ ((fundamental_bijective h).mapsTo (half_core L (real_half h t)))
  rw [he]
  exact (fundamental_bijective h).mapsTo (real_advanced h t)

theorem compare (p : Sewing L ψ D) :
    ∃ r : ℂ, ∀ z ∈ core L, period * A (J₀ L z) = r + ψ z := by
  let f := fun z => period * A (J₀ L z)
  have ha : AnalyticOnNhd ℂ f (core L) := fun z hz =>
    analyticAt_const.mul ((q.analytic _ ((fundamental_bijective h).mapsTo hz)).comp
      (Maps.J_analytic L (zone_chart (core_zone h hz)).ne))
  have hs (t : ℝ) : f (advance L t) = f t + period := by
    unfold f
    rw [q.jump h, mul_add, mul_one]
  have hi : InjOn (exp ∘ f) (half L) := by
    intro z hz w hw he
    exact (fundamental_bijective h).injOn (half_core L hz) (half_core L hw)
      (q.tiles.injOn (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) he)
  exact p.unique_shift h ha hs hi

theorem normalized_eq (p : Sewing L ψ D) {z w : ℂ}
    (hz : z ∈ core L) (hw : w ∈ core L) (he : J₀ L w = 1) :
    A (J₀ L z) = (ψ z - ψ w) / period := by
  obtain ⟨r,hr⟩ := q.compare h p
  have hw' := hr _ hw
  rw [he,q.normalized,mul_zero] at hw'
  rw [eq_div_iff period_ne,mul_comm,hr z hz]
  linear_combination -hw'

theorem unique (r : IsKneserAbel L B) : EqOn A B (fundamental L) := by
  obtain ⟨u,hu⟩ := Weld.inside_exists h
  have p := inside_sewing h hu
  have h1 : (1:ℂ) ∈ fundamental L := by
    simpa using (fundamental_real h).mpr
      (show (1:ℝ) ∈ Icc (m L) ‖P L‖ from ⟨h.m_range.2.le,(radius_gt h).le⟩)
  obtain ⟨w,hw,he⟩ := (fundamental_bijective h).surjOn h1
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (fundamental_bijective h).surjOn hx
  rw [q.normalized_eq h p hz hw he,r.normalized_eq h p hz hw he]

theorem injective : InjOn A (fundamental L) := by
  obtain ⟨u,hu⟩ := Weld.inside_exists h
  have p := inside_sewing h hu
  obtain ⟨r,hr⟩ := q.compare h p
  intro x hx y hy he
  obtain ⟨z,hz,rfl⟩ := (fundamental_bijective h).surjOn hx
  obtain ⟨w,hw,rfl⟩ := (fundamental_bijective h).surjOn hy
  have hh := hr _ hz
  rw [he,hr _ hw] at hh
  exact congrArg _ (p.core_injective h hz hw (add_left_cancel hh.symm))

end IsKneserAbel

theorem IsKneserReal.unique (p : IsKneserReal L a) (h : Certificate L)
    (q : IsKneserReal L b) : EqOn a b (Icc 0 1) := by
  obtain ⟨A,hA,ha⟩ := p.agrees
  obtain ⟨B,hB,hb⟩ := q.agrees
  obtain ⟨x,hx,hy⟩ := exists_between h.m_range.2
  refine p.analytic.eqOn_of_preconnected_of_eventuallyEq q.analytic isPreconnected_Icc
    (show x ∈ Icc (0:ℝ) 1 from ⟨h.m_range.1.le.trans hx.le,hy.le⟩) ?_
  filter_upwards [Icc_mem_nhds hx hy] with y hy'
  apply ofReal_injective
  rw [← ha y hy',← hb y hy']
  exact hA.unique h hB ((fundamental_real h).mpr ⟨hy'.1,hy'.2.trans (radius_gt h).le⟩)

theorem IsKneserReal.deriv_eq (p : IsKneserReal L a) (h : Certificate L)
    (q : IsKneserReal L b) : EqOn (deriv a) (deriv b) (Icc 0 1) := by
  intro x hx
  have hu := uniqueDiffOn_Icc zero_lt_one x hx
  rw [← (p.analytic _ hx).differentiableAt.derivWithin hu,
      ← (q.analytic _ hx).differentiableAt.derivWithin hu]
  exact derivWithin_congr (p.unique h q) (p.unique h q hx)

end TetrationEnergy.Single
