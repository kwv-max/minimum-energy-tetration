import TetrationEnergy.Single.Estimates.Arc
import TetrationEnergy.Single.Estimates.WeakConvergence
import TetrationEnergy.Single.Contour.ContourAngular
import TetrationEnergy.Single.Fourier.FourierCoordinates
import TetrationEnergy.Single.Fixed.FixedPoint

/-! Reduction to geometric data. No uniform estimate, limit, or compactness
assumption on the functions being minimized is part of the atlas. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
open scoped Real ComplexConjugate

variable {L κ T d u δ : ℝ} {X U W : ℂ → ℂ} {D : ℝ → ℝ}

theorem no_escape_of_charts (hL : 0 < L) (hk : 1 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U)
    (hp : Contour.ExteriorPath κ T U)
    (hs : ∀ w ∈ disk, X (conj w) = conj (X w))
    (hr : Strip.ShiftGeometry L κ T u δ X)
    (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68) :
    NoEscape L κ T X := by
  intro φ hφ v hg c hc hn hz hv
  have ht := hx.angle
  have hm := Real.sin_pos_of_mem_Ioo ht
  have he : δ ∈ Ioo 0 π := ⟨by linarith [hD.1],by linarith [hD.2,Real.pi_gt_three]⟩
  obtain ⟨C,_,hb⟩ := Contour.angularForm_cost hL (zero_lt_one.trans hk) hx hu hp
  exact impossible_traces (m := 2*π*Real.sin T) (by positivity) hU.1 hU.2 hD.1 hD.2
    (fun i => Strip.scaledPull T (c i) (v i).A X)
    (fun i => Strip.scaledPull T (c i) (v i).B (image L X))
    (fun i => (Strip.scaled_regular hx hL _ _).1)
    (fun i => (Strip.scaled_regular hx hL _ _).2)
    (fun i => (Strip.scaled_reflects hx hL hs _ _).1)
    (fun i => (Strip.scaled_reflects hx hL hs _ _).2)
    (fun i => Arc.unit_size hx hL (v i) (hn i))
    (Arc.small_form hx hL v c hn hz (Eventually.of_forall fun i => hb (v i) (hg i)))
    (hr.error_cutoff hx hL hk he hφ v hg c hc hn hz hv.1 hv.2)

/-- All hypotheses concern the charts at one fixed base. -/
structure Atlas (L κ T d u δ : ℝ) (X U W : ℂ → ℂ) (D : ℝ → ℝ) : Prop where
  radius : 1 < κ
  inside : DiskGeometry T d X
  outside : ExteriorMap L κ T d X U
  contour : Contour.ExteriorPath κ T U
  symmetry : ∀ w ∈ disk, X (conj w) = conj (X w)
  bottom : ∀ x : ℝ, image L X (Strip.chi T (Strip.delta x 0)) ∈ X '' disk
  top : ∀ x : ℝ, X (Strip.chi T (Strip.delta x π)) ∈ image L X '' disk
  margin : closure (X '' disk ∩ image L X '' disk) ⊆ tube κ
  common : Strip.CommonCoordinate T (Strip.delta u δ) X (image L X)
  segment : CoversUnit L X
  quotient : OrbitCover L T X W
  speed : FitsReal W D

theorem Atlas.near_minimum (h : Atlas L κ T d u δ X U W D)
    (hL : 0 < L) (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) :
    TendstoUniformlyOn f (fun x => D 0 / D x) atTop (Icc 0 1) := by
  have he : δ ∈ Ioo 0 π := ⟨by linarith [hD.1],by linarith [hD.2,Real.pi_gt_three]⟩
  have hr := Strip.ShiftGeometry.of_overlap h.inside hL he h.bottom h.top h.margin h.common
  have hn := no_escape_of_charts hL h.radius h.inside h.outside h.contour h.symmetry hr hU hD
  exact weak_near_of_cover hL h.radius (h.inside.diskTrace hL) h.segment
    (subset_closure.trans h.margin) h.quotient h.speed (h.outside.radialTrace h.inside hL)
    hn f hf hm hb

theorem Atlas.minimum (h : Atlas L κ T d (Fixed.u L) (Fixed.δ L) X U W D)
    (hL : 0 < L) (hcert : Fixed.Certificate L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x => D 0 / D x) atTop (Icc 0 1) := by
  exact h.near_minimum hL ⟨hcert.horizontal.1.le,hcert.horizontal.2.le⟩
    ⟨hcert.vertical.1.le,hcert.vertical.2.le⟩ f (fun n => (hf n).1) zero_le_one
    (Eventually.of_forall fun n => by simpa using (hf n).2)

end TetrationEnergy.Single
