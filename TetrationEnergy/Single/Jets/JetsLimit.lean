import TetrationEnergy.Single.Jets.JetsAtlas
import TetrationEnergy.Single.Geometry.WeldedLimit

/-! Uniform convergence of all fixed derivatives on the closed interval,
directly from the welded charts. The energy order is n+1, so a fixed order
j has a continuous representative as soon as n ≥ j. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

open scoped Real ComplexConjugate

variable {L κ T : ℝ} {X U W : ℂ → ℂ} {D : ℝ → ℝ}

namespace WeldedCharts

variable (h : WeldedCharts L κ T X U) (hc : Fixed.Certificate L)
    (hk : 1 < κ) (hp : Contour.ExteriorPath κ T U)
    (hs : ∀ w ∈ disk, X (conj w) = conj (X w))
    (hb : ∀ x : ℝ, image L X (Strip.chi T (Strip.delta x 0)) ∈ X '' disk)
    (ht : ∀ x : ℝ, X (Strip.chi T (Strip.delta x π)) ∈ image L X '' disk)
    (hm : closure (X '' disk ∩ image L X '' disk) ⊆ tube κ)
    (hu : CoversUnit L X) (hw : OrbitCover L T X W) (hd : FitsReal W D)

include h hc hk hp hs hb ht hm hu hw hd

/-- Every fixed order converges, including both one-sided endpoint values. -/
theorem limit_jets (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) :=
  (h.atlas hc hk hp hs hb ht hm hu hw hd).minimum_jets hc.root.Lpos hc f hf j

/-- The same limit applies under an eventual fixed-factor energy comparison. -/
theorem near_jets (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    {M : ℝ} (hM : 0 ≤ M) (hE : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) :=
  (h.atlas hc hk hp hs hb ht hm hu hw hd).near_jets hc.root.Lpos
    ⟨hc.horizontal.1.le,hc.horizontal.2.le⟩ ⟨hc.vertical.1.le,hc.vertical.2.le⟩ f hf hM hE j

theorem limit_representatives (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n))
    (j : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ᶠ n in atTop, WeakRepresentative j (f n) (g n)) :
    TendstoUniformlyOn g (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1))
      atTop (Icc 0 1) :=
  uniform_of_representatives (fun n => (hf n).1)
    (h.limit_jets hc hk hp hs hb ht hm hu hw hd f hf j) hg

theorem near_representatives (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    {M : ℝ} (hM : 0 ≤ M) (hE : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g)
    (j : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ᶠ n in atTop, WeakRepresentative j (f n) (g n)) :
    TendstoUniformlyOn g (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1))
      atTop (Icc 0 1) :=
  uniform_of_representatives hf (h.near_jets hc hk hp hs hb ht hm hu hw hd f hf hM hE j) hg

theorem limit_sobolev_jets (v : ∀ n, Sobolev n) (hv : ∀ n, (v n).IsMinimum L) (j : ℕ) :
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) :=
  (h.atlas hc hk hp hs hb ht hm hu hw hd).minimum_sobolev_jets hc.root.Lpos hc v hv j

theorem near_sobolev_jets (v : ∀ n, Sobolev n) (hv : ∀ n, (v n).matches L)
    {M : ℝ} (hM : 0 ≤ M) (hE : ∀ᶠ n in atTop, ∀ w : Sobolev n, w.matches L →
      (v n).energy ≤ M^2 * w.energy) (j : ℕ) :
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) :=
  (h.atlas hc hk hp hs hb ht hm hu hw hd).near_sobolev_jets hc.root.Lpos
    ⟨hc.horizontal.1.le,hc.horizontal.2.le⟩ ⟨hc.vertical.1.le,hc.vertical.2.le⟩ v hv hM hE j

end WeldedCharts

end TetrationEnergy.Single

