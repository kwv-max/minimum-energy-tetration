import Mathlib.Analysis.Complex.HasPrimitives
import TetrationEnergy.Single.Warp.WarpCore

/-! Removing a horizontal line by Morera's theorem. The two closed subrectangles
share their horizontal side, whose integrals cancel with opposite orientations. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex MeasureTheory Warp
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : ℂ → E} {U : Set ℂ} {a b c d h : ℝ}

private def edgeBoundary (f : ℂ → E) (a b c d : ℝ) : E :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I • (∫ y : ℝ in c..d, f (b + y * I)) - I • (∫ y : ℝ in c..d, f (a + y * I))

private theorem edge_zero (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ h → DifferentiableAt ℂ f z)
    (hr : [[a,b]] ×ℂ [[c,d]] ⊆ U)
    (hcut : h ∉ Ioo (min c d) (max c d)) : edgeBoundary f a b c d = 0 := by
  have hs : DifferentiableOn ℂ f (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) := by
    intro z hz
    have hu : z ∈ U := hr ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    exact (hd z hu (fun he => hcut (he ▸ hz.2))).differentiableWithinAt
  have hi := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f (point a c) (point b d) (by simpa only [point_re, point_im] using hc.mono hr)
      (by simpa only [point_re, point_im] using hs)
  simpa only [edgeBoundary, point_re, point_im] using hi

private theorem edge_add (hc : ContinuousOn f ([[a,b]] ×ℂ [[c,d]])) (hh : h ∈ [[c,d]]) :
    edgeBoundary f a b c h + edgeBoundary f a b h d = edgeBoundary f a b c d := by
  have vert (x l r : ℝ) (hx : x ∈ [[a,b]]) (hr : [[l,r]] ⊆ [[c,d]]) :
      IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume l r := by
    have hm : MapsTo (point x) [[l,r]] ([[a,b]] ×ℂ [[c,d]]) := by
      intro y hy
      exact ⟨by simpa using hx, by simpa using hr hy⟩
    exact (hc.comp (point_continuous x).continuousOn hm).intervalIntegrable
  have he (x : ℝ) (hx : x ∈ [[a,b]]) := intervalIntegral.integral_add_adjacent_intervals
    (vert x c h hx (uIcc_subset_uIcc_left hh)) (vert x h d hx (uIcc_subset_uIcc_right hh))
  unfold edgeBoundary
  rw [← he a left_mem_uIcc, ← he b right_mem_uIcc, smul_add, smul_add]
  abel

/-- A continuous function holomorphic off a horizontal line is holomorphic throughout
the open set. No boundary derivative or extension from either side is required. -/
theorem horizontal_morera [CompleteSpace E] (ho : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ h → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_, hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change edgeBoundary f z.re w.re z.im w.im = 0
  change [[z.re,w.re]] ×ℂ [[z.im,w.im]] ⊆ U at hzw
  by_cases hh : h ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have hm : h ∈ [[z.im,w.im]] := Ioo_subset_Icc_self hh
    have hl : [[z.re,w.re]] ×ℂ [[z.im,h]] ⊆ U :=
      fun _ hv => hzw ⟨hv.1, uIcc_subset_uIcc_left hm hv.2⟩
    have hr : [[z.re,w.re]] ×ℂ [[h,w.im]] ⊆ U :=
      fun _ hv => hzw ⟨hv.1, uIcc_subset_uIcc_right hm hv.2⟩
    rw [← edge_add (hc.mono hzw) hm, edge_zero hc hd hl, edge_zero hc hd hr, add_zero]
    · exact left_notMem_uIoo
    · exact right_notMem_uIoo
  · exact edge_zero hc hd hzw hh

end TetrationEnergy.Single.Orbit
