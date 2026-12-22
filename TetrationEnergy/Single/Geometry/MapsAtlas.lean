import TetrationEnergy.Single.Geometry.MapsMargin
import TetrationEnergy.Single.Geometry.MapsSegment
import TetrationEnergy.Single.Geometry.MapsOuter
import TetrationEnergy.Single.Geometry.WeldedLimit
import TetrationEnergy.Single.Orbit.OrbitGeometry

/-! Assemble the analytic charts and the contour of the atlas. The two
angle bounds used for the physical margin follow from the same geometric
data that control the quotient. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real Warp
variable {L T d : ℝ} {σ χ W : ℂ → ℂ} {D : ℝ → ℝ}

theorem Welded.atlas (g : Welded L T σ)
    (hi : Compatible L T χ σ) (h : Contour.PoleLift d χ) (hc : Contour.BaseBounds L T d)
    (hupper : ∀ x, |x| ≤ 5.5 → profile σ x (T+2*π) - 2*π ∈ Icc 0 (Fixed.θ L))
    (hfloor : ∀ x, |x| ≤ 5 → profile σ x (T+π) - 2*π ∈ Icc (-2.43) 0)
    (hq : OrbitCover L T (X L T σ) W) (hf : FitsReal W D) :
    Atlas L (capacity L T σ) T (Fixed.β L).re (Fixed.u L) (Fixed.δ L)
      (X L T σ) (U L T σ) W D :=
  g.charts.atlas g.certificate (g.radius hi h hc) (g.contour hi h hc)
    (fun _ hw => g.X_reflect (ball_subset_away _ hw)) g.bottom g.top
    (g.margin hc (g.capacity_eq hi h) hupper hfloor) g.segment hq hf

variable (s : Orbit.Shape L T σ)
include s

theorem upper_of_shape (x : ℝ) (hx : |x| ≤ 5.5) :
    profile σ x (T+2*π) - 2*π ∈ Icc 0 (Fixed.θ L) := by
  have hm := s.center_band x hx
  refine ⟨hm.2.1.le,?_⟩
  by_contra! he
  have hz : point x (Fixed.θ L) ∈ regionX σ T := by
    rw [regionX,point_band]
    exact ⟨(s.order _).first.trans (hm.1.trans s.certificate.root.angle.1),he⟩
  have ht := s.X_below hz
  rw [point_im] at ht
  exact (lt_irrefl _ ht)

theorem floor_of_shape (x : ℝ) (hx : |x| ≤ 5) :
    profile σ x (T+π) - 2*π ∈ Icc (-2.43) 0 := by
  have hx' : |x| ≤ 5.5 := hx.trans (by norm_num)
  have h := s.center_floor x hx'
  rw [Orbit.floorHeight, max_eq_left (sub_nonpos.mpr hx), mul_zero,sub_zero] at h
  exact ⟨h,((s.order x).first.trans (s.center_band x hx').1).le⟩

theorem margin_of_shape (hi : Compatible L T χ σ)
    (h : Contour.PoleLift d χ) (hc : Contour.BaseBounds L T d) :
    closure (X L T σ '' disk ∩ image L (X L T σ) '' disk) ⊆ tube (capacity L T σ) :=
  s.margin hc (s.capacity_eq hi h) (upper_of_shape s) (floor_of_shape s)

theorem atlas_of_cover (hi : Compatible L T χ σ)
    (h : Contour.PoleLift d χ) (hc : Contour.BaseBounds L T d)
    (hq : OrbitCover L T (X L T σ) W) (hf : FitsReal W D) :
    Atlas L (capacity L T σ) T (Fixed.β L).re (Fixed.u L) (Fixed.δ L)
      (X L T σ) (U L T σ) W D :=
  s.toWelded.atlas hi h hc (upper_of_shape s) (floor_of_shape s) hq hf

end TetrationEnergy.Single.Maps
