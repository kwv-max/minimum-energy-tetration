import TetrationEnergy.Single.Geometry.MapsAtlas
import TetrationEnergy.Single.Orbit.OrbitGrowth
import TetrationEnergy.Single.Orbit.OrbitReal

/-!
# The geometric atlas from the two strips

The extended first coordinate determines both disk charts, the capacity,
the contour and the overlap. The second welding supplies the regular
orbit quotient and its real speed. No separate assumptions on the disk
maps or on the quotient are needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real
variable {L T d c : ℝ} {σ χ b₀ : ℂ → ℂ} {u v : Weld.Cb}

theorem atlas (s : Orbit.Shape L T σ) (hi : Compatible L T χ σ)
    (h : Contour.PoleLift d χ) (hc : Contour.BaseBounds L T d)
    (p : Weld.Inside s.certificate v) :
    Atlas L (capacity L T σ) T (Fixed.β L).re (Fixed.u L) (Fixed.δ L)
      (X L T σ) (U L T σ) (Orbit.W L T σ (Weld.ψ L v))
      (deriv (Orbit.alpha L T σ (Weld.ψ L v))) := by
  have hs := Orbit.inside_sewing s.certificate p
  exact atlas_of_cover s hi h hc (s.cover hs (Orbit.inside_drift s.certificate p)) (s.W_fits hs)

theorem atlas_of_fit (s : Orbit.Shape L T σ) (o : Weld.Outside L u c)
    (hi : Compatible L T (Weld.χ L u c) σ)
    (hf : Contour.PoleFit L (Weld.χ L u c) b₀)
    (hc : Contour.BaseBounds L T (deriv (Weld.χ L u c) (Contour.axis 0)).re)
    (p : Weld.Inside s.certificate v) :
    Atlas L (capacity L T σ) T (Fixed.β L).re (Fixed.u L) (Fixed.δ L)
      (X L T σ) (U L T σ) (Orbit.W L T σ (Weld.ψ L v))
      (deriv (Orbit.alpha L T σ (Weld.ψ L v))) :=
  atlas s hi (hf.lift s.certificate (o.vert.chi_analytic o.edges.covers)
    o.reflect o.normalize) hc p

theorem limit (s : Orbit.Shape L T σ) (hi : Compatible L T χ σ)
    (h : Contour.PoleLift d χ) (hc : Contour.BaseBounds L T d)
    (p : Weld.Inside s.certificate v)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x => deriv (Orbit.alpha L T σ (Weld.ψ L v)) 0 /
      deriv (Orbit.alpha L T σ (Weld.ψ L v)) x) atTop (Icc 0 1) :=
  (atlas s hi h hc p).minimum s.certificate.root.Lpos s.certificate f hf

end TetrationEnergy.Single.Maps
