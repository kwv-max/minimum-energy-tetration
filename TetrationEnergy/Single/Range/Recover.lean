import TetrationEnergy.Single.Range.RecoverFamily
import TetrationEnergy.Single.Conclusion

/-!
# All single-order conclusions from the atlas at a certified base

The rate and recovery bounds hold simultaneously for all the original
Sobolev competitors at each sufficiently high order. In particular any
choice of minimizers satisfies the stated bounds.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Filter

variable {L c : ℝ} {u : Weld.Cb} {K : Set ℝ}

theorem least_bound (h : Fixed.Certificate L) (ha : HasAtlas L)
    (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Least L k g →
      Recovers L k g ∧ CoordinateBounds L j K g (C * (k:ℝ)^(-Rate.exponent L)) := by
  obtain ⟨C,hC,hb⟩ := coordinate_bound h ha zero_le_one j hK hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with k hn hk g hg
  exact hn g hg.1 (by rw [one_mul]; exact hg.2 _ (minimumAt_least h.root.Lpos hk).1)

theorem single_order_of_atlas (h : Fixed.Certificate L) (ha : HasAtlas L) : Results L where
  polynomial _ hk := least_polynomial h.root.Lpos hk
  minimum _ hk := minimumAt_least h.root.Lpos hk
  abel := kneser_spec_of_certificate h
  complex := kneserTower_spec_of_certificate h
  laws := kneser_laws_of_certificate h
  identification _ hx := kneserSpeed_tower_of_certificate h hx
  convergence := by
    obtain ⟨_,_,_,_,_,r⟩ := ha
    have hu := r.minimum h.root.Lpos h _ (minimumSequence_minimizes h.root.Lpos)
    exact fun V hV => (tendsto_sub_atTop_nat 1).eventually (hu V hV)
  exponent := exponent_gt_six h
  range := ⟨fun e => e.symm ▸ Rate.exponent_two,fun e => e.symm ▸ Rate.exponent_e⟩
  near _ hm j := by
    obtain ⟨C,hC,hb⟩ := coordinate_bound h ha hm j isCompact_empty (empty_subset _)
    exact ⟨C,hC,hb.mono fun _ hn g hg he => (hn g hg he).2.speed⟩
  coordinates _ hm J _ hK hs := full_bound h ha hm J hK hs
  jets _ hf j := by
    obtain ⟨C,hC,hb⟩ := least_bound h ha j isCompact_empty (empty_subset _)
    exact ⟨C,hC,(hb.and hf).mono fun _ hn => (hn.1 _ hn.2).2.speed⟩
  abelJets _ hf j := by
    obtain ⟨C,hC,hb⟩ := least_bound h ha j isCompact_empty (empty_subset _)
    exact ⟨C,hC,(hb.and hf).mono fun _ hn => (hn.1 _ hn.2).2.abel⟩
  inverseJets _ hf j := by
    obtain ⟨C,hC,hb⟩ := least_bound h ha j isCompact_empty (empty_subset _)
    exact ⟨C,hC,(hb.and hf).mono fun _ hn => (hn.1 _ hn.2).2.inverse⟩
  recovery := by
    obtain ⟨_,_,hb⟩ := least_bound h ha 0 isCompact_empty (empty_subset _)
    exact hb.mono fun _ hn g hg => (hn g hg).1
  smooth _ hf := by
    obtain ⟨_,_,hb⟩ := least_bound h ha 0 isCompact_empty (empty_subset _)
    exact (hb.and hf).mono fun _ hn => ⟨(hn.1 _ hn.2).1.solution,(hn.1 _ hn.2).1.smooth⟩
  heights _ hf j _ hK hs := by
    obtain ⟨C,hC,hb⟩ := least_bound h ha j hK hs
    exact ⟨C,hC,(hb.and hf).mono fun _ hn => (hn.1 _ hn.2).2.tower⟩

/-- The same conclusions as at the two endpoints, using only the
shape, exterior path and three scalar inequalities at this base. -/
theorem results (p : Weld.Outside L u c)
    (s : Orbit.Shape L (Weld.spanT L u c) (Band.extended L u c))
    (q : Weld.ContourResult L (Weld.spanT L u c) (Weld.kappa L u c) (Band.extended L u c))
    (he : Endpoints L (Weld.kappa L u c)) : Results L :=
  single_order_of_atlas s.certificate (hasAtlas p s q he)

end TetrationEnergy.Single.RangeProof
