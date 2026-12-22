import TetrationEnergy.Single.Geometry.MapsSector
import Mathlib.Analysis.Complex.AbsMax

/-!
# A maximum principle for the overlap band

Cut the band on two vertical lines where the tail estimate applies.
The frontier of the resulting bounded open set consists only of graph
points or cut points. This gives a bound on the closure in physical
space without assuming a parametrization of that closure.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real Warp
variable {b t : ℝ → ℝ} {f : ℂ → ℂ} {R C κ : ℝ}

theorem maximum_on_band (hb : Continuous b) (ht : Continuous t)
    (ha : AnalyticOnNhd ℂ f (closedBand b t)) (hR : 0 ≤ R)
    (hleft : ∀ x, |x| ≤ R → ‖f (point x (b x))‖ ≤ C)
    (hright : ∀ x, |x| ≤ R → ‖f (point x (t x))‖ ≤ C)
    (htail : ∀ z, R ≤ |z.re| → ‖f z‖ ≤ C) :
    ∀ z ∈ band b t, ‖f z‖ ≤ C := by
  let S := band b t ∩ {z : ℂ | |z.re| < R}
  have ho : IsOpen S := (band_open hb ht).inter
    (isOpen_lt Complex.continuous_re.abs continuous_const)
  have hm : closure S ⊆ closedBand b t ∩ {z : ℂ | |z.re| ≤ R} :=
    closure_minimal (fun z hz => ⟨band_subset b t hz.1,(show |z.re| < R from hz.2).le⟩)
      ((band_closed hb ht).inter (isClosed_le Complex.continuous_re.abs continuous_const))
  have hs : Bornology.IsBounded S := by
    have hn : (Icc (-R) R).Nonempty := nonempty_Icc.mpr (neg_le_self hR)
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn hn hb.continuousOn
    obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn hn ht.continuousOn
    have h := (isCompact_Icc (a := -R) (b := R)).reProdIm
      (isCompact_Icc (a := b x) (b := t y))
    refine h.isBounded.subset fun z hz => ?_
    have he : z.re ∈ Icc (-R) R := abs_le.mp hz.2.le
    exact ⟨he, (hx he).trans hz.1.1.le, hz.1.2.le.trans (hy he)⟩
  have hd : DiffContOnCl ℂ f S :=
    DifferentiableOn.diffContOnCl fun _ hz =>
      (ha _ (hm hz).1).differentiableAt.differentiableWithinAt
  have hf : ∀ z ∈ frontier S, ‖f z‖ ≤ C := by
    intro z hz
    have he := (hm hz.1).1
    rcases le_or_gt R |z.re| with h|h
    · exact htail z h
    rcases he.1.eq_or_lt with hl|hl
    · have h' := hleft z.re h.le
      rwa [hl, point_parts] at h'
    rcases he.2.eq_or_lt with hu|hu
    · have h' := hright z.re h.le
      rwa [← hu, point_parts] at h'
    exact (hz.2 (ho.interior_eq.symm ▸ (show z ∈ S from ⟨⟨hl,hu⟩,h⟩))).elim
  intro z hz
  rcases le_or_gt R |z.re| with h|h
  · exact htail z h
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hs hd hf (subset_closure ⟨hz,h⟩)

theorem gauge_on_band (hb : Continuous b) (ht : Continuous t)
    (ha : AnalyticOnNhd ℂ f (closedBand b t)) (hR : 0 ≤ R)
    (hleft : ∀ x, |x| ≤ R → gauge (f (point x (b x))) ≤ C)
    (hright : ∀ x, |x| ≤ R → gauge (f (point x (t x))) ≤ C)
    (htail : ∀ z, R ≤ |z.re| → gauge (f z) ≤ C) :
    ∀ z ∈ band b t, gauge (f z) ≤ C := by
  have h₀ := maximum_on_band hb ht ha hR
    (fun x hx => (max_le_iff.mp (hleft x hx)).1)
    (fun x hx => (max_le_iff.mp (hright x hx)).1)
    (fun z hz => (max_le_iff.mp (htail z hz)).1)
  have h₁ := maximum_on_band hb ht (f := fun z => f z - 1)
    (fun z hz => (ha z hz).sub analyticAt_const) hR
    (fun x hx => (max_le_iff.mp (hleft x hx)).2)
    (fun x hx => (max_le_iff.mp (hright x hx)).2)
    (fun z hz => (max_le_iff.mp (htail z hz)).2)
  exact fun z hz => max_le (h₀ _ hz) (h₁ _ hz)

theorem closure_tube {S : Set ℂ} (hc : C < κ) (hs : ∀ z ∈ S, gauge z ≤ C) :
    closure S ⊆ tube κ := by
  have h : closure S ⊆ {z | gauge z ≤ C} :=
    closure_minimal (fun z hz => hs z hz) (isClosed_le gauge_continuous continuous_const)
  exact fun _ hz => lt_of_le_of_lt (h hz) hc

end TetrationEnergy.Single.Maps
