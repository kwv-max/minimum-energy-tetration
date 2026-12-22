import TetrationEnergy.Single.Warp.WarpCore

/-! Vertical lines in a band between two graphs. Boundary heights may vary,
as long as the desired open horizontal strip lies between them on every
vertical line. This also covers the middle part of the range of g. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Filter Set Topology

structure Vertical (b t : ℝ → ℝ) (a : ℝ) (σ : ℂ → ℂ) : Prop where
  bottom : Continuous b
  top : Continuous t
  ordered : ∀ x, b x < t x
  continuous : ContinuousOn σ (closedBand b t)
  diff : DifferentiableOn ℂ σ (band b t)
  positive : 0 < a
  lower : ∀ z ∈ band b t, a ≤ (deriv σ z).re

def vertical (σ : ℂ → ℂ) (x y : ℝ) := (σ (point x y)).im

/-- Invert the imaginary coordinate on the closed vertical segment at x. -/
def height (σ : ℂ → ℂ) (b t : ℝ → ℝ) (s x : ℝ) :=
  Function.invFunOn (vertical σ x) (Icc (b x) (t x)) s

def levelPoint (σ : ℂ → ℂ) (b t : ℝ → ℝ) (s x : ℝ) :=
  point x (height σ b t s x)

/-- The real part after fixing the imaginary part of the image. -/
def level (σ : ℂ → ℂ) (b t : ℝ → ℝ) (s x : ℝ) :=
  (σ (levelPoint σ b t s x)).re

def Covers (σ : ℂ → ℂ) (b t : ℝ → ℝ) (l h : ℝ) : Prop :=
  ∀ x, vertical σ x (b x) ≤ l ∧ h ≤ vertical σ x (t x)

def FlatBoundary (σ : ℂ → ℂ) (b t : ℝ → ℝ) (l h : ℝ) : Prop :=
  ∀ x, vertical σ x (b x) = l ∧ vertical σ x (t x) = h

variable {σ : ℂ → ℂ} {b t : ℝ → ℝ} {l h a s x y r : ℝ} {z w : ℂ}

theorem FlatBoundary.covers (hb : FlatBoundary σ b t l h) : Covers σ b t l h :=
  fun x => ⟨(hb x).1.le,(hb x).2.ge⟩

namespace Vertical

variable (v : Vertical b t a σ)
include v

theorem strict_deriv (hz : z ∈ band b t) :
    HasStrictDerivAt σ (deriv σ z) z :=
  (v.diff.analyticOnNhd (band_open v.bottom v.top) z hz).hasStrictDerivAt

theorem deriv_pos (hz : z ∈ band b t) : 0 < (deriv σ z).re :=
  v.positive.trans_le (v.lower z hz)

theorem vertical_continuous (x : ℝ) :
    ContinuousOn (vertical σ x) (Icc (b x) (t x)) :=
  Complex.continuous_im.comp_continuousOn
    (v.continuous.comp (point_continuous x).continuousOn (fun _ hy => point_closedBand.mpr hy))

theorem vertical_deriv (hy : y ∈ Ioo (b x) (t x)) :
    HasDerivAt (vertical σ x) (deriv σ (point x y)).re y :=
  (vertical_im (v.strict_deriv (point_band.mpr hy))).hasDerivAt

theorem vertical_gap {y' : ℝ} (hy : y ∈ Icc (b x) (t x)) (hy' : y' ∈ Icc (b x) (t x))
    (hyy : y ≤ y') :
    a*(y'-y) ≤ vertical σ x y' - vertical σ x y := by
  refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    (v.vertical_continuous x) ?_ ?_ y hy y' hy' hyy
  · rw [interior_Icc]
    exact fun _ hg => (v.vertical_deriv hg).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu
    rw [(v.vertical_deriv hu).deriv]
    exact v.lower _ (point_band.mpr hu)

theorem vertical_mono (x : ℝ) : StrictMonoOn (vertical σ x) (Icc (b x) (t x)) :=
  fun _ hy _ hy' hyy => sub_pos.mp ((mul_pos v.positive (sub_pos.mpr hyy)).trans_le
    (v.vertical_gap hy hy' hyy.le))

theorem vertical_image (x : ℝ) :
    vertical σ x '' Icc (b x) (t x) =
      Icc (vertical σ x (b x)) (vertical σ x (t x)) :=
  (v.vertical_continuous x).image_Icc_of_monotoneOn (v.ordered x).le (v.vertical_mono x).monotoneOn

theorem vertical_image_open (x : ℝ) :
    vertical σ x '' Ioo (b x) (t x) =
      Ioo (vertical σ x (b x)) (vertical σ x (t x)) :=
  (v.vertical_continuous x).image_Ioo_of_strictMonoOn (v.ordered x).le (v.vertical_mono x)

theorem height_unique (hz : z ∈ closedBand b t) :
    height σ b t (σ z).im z.re = z.im := by
  have h := (v.vertical_mono z.re).injOn.leftInvOn_invFunOn
    (show z.im ∈ Icc (b z.re) (t z.re) from hz)
  have he : vertical σ z.re z.im = (σ z).im := by simp [vertical]
  rw [he] at h
  exact h

theorem levelPoint_recover (hz : z ∈ closedBand b t) :
    levelPoint σ b t (σ z).im z.re = z := by
  rw [levelPoint,v.height_unique hz,point_parts]

theorem level_recover (hz : z ∈ closedBand b t) :
    level σ b t (σ z).im z.re = (σ z).re := by
  rw [level,v.levelPoint_recover hz]

theorem levelPoint_spec (hs : s ∈ Ioo (vertical σ x (b x)) (vertical σ x (t x))) :
    levelPoint σ b t s x ∈ band b t ∧
      σ (levelPoint σ b t s x) = point (level σ b t s x) s := by
  rw [← v.vertical_image_open x] at hs
  obtain ⟨u,hu,rfl⟩ := hs
  have h : height σ b t (vertical σ x u) x = u :=
    (v.vertical_mono x).injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self hu)
  rw [level,levelPoint,h]
  exact ⟨point_band.mpr hu,(point_parts _).symm⟩

theorem level_derivative (hs : s ∈ Ioo (vertical σ x (b x)) (vertical σ x (t x))) :
    HasStrictDerivAt (level σ b t s)
      (speed (deriv σ (levelPoint σ b t s x))) x := by
  obtain ⟨hz,he⟩ := v.levelPoint_spec hs
  have hc := level_deriv (line := fun u => point u s) (proj := Complex.re)
    (q := level σ b t s) (v.strict_deriv hz) (v.deriv_pos hz) he (point_continuous' s)
    (fun h => horizontal_re h) (by
      filter_upwards [(band_open v.bottom v.top).eventually_mem hz] with w hw
      intro u hh
      have h := v.level_recover (band_subset b t hw)
      rw [hh,point_im,point_re] at h
      exact h)
  simpa only [levelPoint,point_re] using hc

variable (hc : Covers σ b t l h)
include hc

omit v in
theorem between (hs : s ∈ Ioo l h) (x : ℝ) :
    s ∈ Ioo (vertical σ x (b x)) (vertical σ x (t x)) :=
  ⟨(hc x).1.trans_lt hs.1,hs.2.trans_le (hc x).2⟩

theorem level_gap (hs : s ∈ Ioo l h) (hxy : x ≤ y) :
    a*(y-x) ≤ level σ b t s y - level σ b t s x := by
  have hd (u : ℝ) := (v.level_derivative (between hc hs u)).hasDerivAt
  apply mul_sub_le_image_sub_of_le_deriv (fun u => (hd u).differentiableAt) _ hxy
  intro u
  rw [(hd u).deriv]
  have hm := (v.levelPoint_spec (between hc hs u)).1
  exact (v.lower _ hm).trans (speed_lower (v.deriv_pos hm))

theorem level_bijective (hs : s ∈ Ioo l h) :
    StrictMono (level σ b t s) ∧ Function.Surjective (level σ b t s) :=
  increasing_bijective v.positive
    (continuous_iff_continuousAt.mpr fun u =>
      (v.level_derivative (between hc hs u)).hasDerivAt.continuousAt)
    (fun _ _ hxy => v.level_gap hc hs hxy)

theorem covers_open : SurjOn σ (band b t) (flat l h) := by
  intro w hw
  obtain ⟨u,hu⟩ := (v.level_bijective hc (s := w.im) hw).2 w.re
  obtain ⟨hz,he⟩ := v.levelPoint_spec (between hc (s := w.im) hw u)
  rw [hu,point_parts] at he
  exact ⟨_,hz,he⟩

theorem unique_at (hz : z ∈ closedBand b t) (hw : w ∈ closedBand b t)
    (hs : σ z ∈ flat l h) (he : σ z = σ w) : z = w := by
  have hr := v.level_recover hz
  rw [he] at hr hs
  have h := (v.level_bijective hc (s := (σ w).im) hs).1.injective
    (hr.trans (v.level_recover hw).symm)
  calc
    z = levelPoint σ b t (σ z).im z.re := (v.levelPoint_recover hz).symm
    _ = w := by rw [he,h,v.levelPoint_recover hw]

end Vertical
end TetrationEnergy.Single.Warp
