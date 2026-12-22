import TetrationEnergy.Single.Geometry.Atlas
import TetrationEnergy.Single.Contour.ContourCertificate
import TetrationEnergy.Single.Montel.MontelStrip

/-! Coercivity and uniform convergence directly from welded charts. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
open scoped Real ComplexConjugate

variable {L κ T : ℝ} {X U W : ℂ → ℂ} {D : ℝ → ℝ}

theorem WeldedCharts.atlas (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L)
    (hk : 1 < κ) (hp : Contour.ExteriorPath κ T U)
    (hs : ∀ w ∈ disk, X (conj w) = conj (X w))
    (hb : ∀ x : ℝ, image L X (Strip.chi T (Strip.delta x 0)) ∈ X '' disk)
    (ht : ∀ x : ℝ, X (Strip.chi T (Strip.delta x π)) ∈ image L X '' disk)
    (hm : closure (X '' disk ∩ image L X '' disk) ⊆ tube κ)
    (hu : CoversUnit L X) (hw : OrbitCover L T X W) (hd : FitsReal W D) :
    Atlas L κ T (Fixed.β L).re (Fixed.u L) (Fixed.δ L) X U W D := by
  obtain ⟨hx,he⟩ := h.geometry hc
  exact ⟨hk,hx,he,hp,hs,hb,ht,hm,h.common hc,hu,hw,hd⟩

theorem WeldedCharts.limit (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L)
    (hk : 1 < κ) (hp : Contour.ExteriorPath κ T U)
    (hs : ∀ w ∈ disk, X (conj w) = conj (X w))
    (hb : ∀ x : ℝ, image L X (Strip.chi T (Strip.delta x 0)) ∈ X '' disk)
    (ht : ∀ x : ℝ, X (Strip.chi T (Strip.delta x π)) ∈ image L X '' disk)
    (hm : closure (X '' disk ∩ image L X '' disk) ⊆ tube κ)
    (hu : CoversUnit L X) (hw : OrbitCover L T X W) (hd : FitsReal W D)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x => D 0 / D x) atTop (Icc 0 1) :=
  (h.atlas hc hk hp hs hb ht hm hu hw hd).minimum hc.root.Lpos hc f hf

end TetrationEnergy.Single
