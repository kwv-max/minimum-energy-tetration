import TetrationEnergy.Single.Geometry.MapsContour
import TetrationEnergy.Single.Contour.ContourSignedPath

/-!
# The signed contour for the actual reciprocal exterior chart

Compatibility on the slab supplies the entire inverse relation used
on the contour and identifies the residue at its starting point.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Real Warp Contour
open Complex (I)
variable {L T d D A a b μ : ℝ} {χ σ : ℂ → ℂ}

theorem Extension.axisCapacity (e : Extension L T σ)
    (hi : Compatible L T χ σ) (h : AxisBounds χ d a b) :
    capacity L T σ = Fixed.Y L * d / sin T := by
  rw [capacity,← e.inverse_deriv hi (h.analytic 0) h.center,h.slope,Complex.ofReal_re]

theorem Ordered.signedMaps (g : Ordered L T σ)
    (hi : Compatible L T χ σ) (h : AxisBounds χ d a b)
    (p : SignedData T d (Fixed.m L) (Fixed.Y L) D A a b μ) :
    StripMaps L T χ σ (U L T σ) := by
  apply g.stripMaps
  intro t ht
  apply hi _ (flat_subset _ _ (axis_mem g.certificate t))
  have hm := h.outer p (Ioc_subset_Icc_self ht)
  rw [inOuter,add_comm π] at hm
  exact slabZ (Ioo_subset_Icc_self hm)

theorem Welded.signedContour (g : Welded L T σ)
    (hi : Compatible L T χ σ) (h : AxisBounds χ d a b)
    (p : SignedData T d (Fixed.m L) (Fixed.Y L) D A a b μ) :
    ExteriorPath (capacity L T σ) T (U L T σ) :=
  (g.signedMaps hi h p).signed_exterior h p (g.axisCapacity hi h)
    g.certificate.Y_range.1.le g.inside g.outside
    fun _ hw => g.X_reflect (ball_subset_away _ hw)

end TetrationEnergy.Single.Maps
