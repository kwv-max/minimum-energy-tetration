import TetrationEnergy.Single.Contour.ContourRoute

/-!
# A geometric criterion for the exterior path

The path in §7 of the geometry appendix consists, on either side, of a
piece from a corner and a piece from the pole. In the reciprocal variable
the pole is a simple zero. The hypotheses here concern only the smooth
curves, the two endpoint distances and the two radial margins. They do
not involve polynomial data, angular integrals or the denominator V.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Topology Metric MeasureTheory Real
variable {X U : ℂ → ℂ} {γ : ℝ → ℂ} {c κ L T d D : ℝ}

theorem simple_zero_lower (hc : ContinuousOn γ (Icc 0 1))
    (hz : γ 0 = 0) (hd : deriv γ 0 ≠ 0) (hne : ∀ r ∈ Ioc (0:ℝ) 1, γ r ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ r ∈ Ioo (0:ℝ) 1, m*r ≤ ‖γ r‖ := by
  have he (r : ℝ) : r • dslope γ 0 r = γ r := by simpa [hz] using sub_smul_dslope γ 0 r
  have hs : ContinuousOn (dslope γ 0) (Icc 0 1) := by
    intro r hr
    by_cases h : r = 0
    · subst r
      exact (continuousAt_dslope_same.mpr (differentiableAt_of_deriv_ne_zero hd)).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h).mpr (hc r hr)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hs.norm
  refine ⟨‖dslope γ 0 x‖,norm_pos_iff.mpr ?_,?_⟩
  · rcases hx.1.eq_or_lt with h|h
    · rwa [← h,dslope_same]
    · intro h0
      exact hne x ⟨h,hx.2⟩ (by rw [← he x,h0,smul_zero])
  · intro r hr
    rw [← he r,norm_smul,Real.norm_of_nonneg hr.1.le,mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin (Ioo_subset_Icc_self hr)) hr.1.le

/-- The two pieces meeting at the point where the appendix switches from
the horizontal ray to the path through infinity. -/
structure HalfPath (κ : ℝ) (U : ℂ → ℂ) (a : ℂ) where
  edge : ℝ → ℂ
  pole : ℝ → ℂ
  start : edge 0 = a
  join : edge 1 = pole 1
  zero : pole 0 = 0
  simple : deriv pole 0 ≠ 0
  nonzero : ∀ r ∈ Ioc (0:ℝ) 1, pole r ≠ 0
  edge_smooth : ∃ D, SmoothPiece edge D
  pole_smooth : ∃ D, SmoothPiece pole D
  edge_radius : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioo (0:ℝ) 1, ‖edge r‖ ≤ 1-c*r
  edge_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) 1, farthest U (edge r) ≤ κ-δ
  pole_radius : ∀ r ∈ Icc (0:ℝ) 1, ‖pole r‖ < 1
  pole_gap : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioo (0:ℝ) 1,
    (farthest U (pole r))^2 + c*‖pole r‖^2 ≤ κ^2

theorem HalfPath.chain {a : ℂ} (p : HalfPath κ U a) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U) :
    Chain κ U (exteriorDen T U) a 0 := by
  obtain ⟨_,hγ⟩ := p.edge_smooth
  obtain ⟨_,hη⟩ := p.pole_smooth
  obtain ⟨c,hc,h1⟩ := p.edge_radius
  obtain ⟨δ,hδ,h2⟩ := p.edge_gap
  obtain ⟨b,hb,h3⟩ := p.pole_gap
  obtain ⟨m,hm,h4⟩ := simple_zero_lower hη.cont p.zero p.simple p.nonzero
  have hedge := corner_chain hκ hx hu hγ hc hδ h1 h2
  rw [p.start,p.join] at hedge
  apply hedge.join
  apply Chain.reverse
  refine pole_chain hκ hx hu hη p.zero (show 0 < b*m^2 by positivity) p.pole_radius ?_
  intro r hr
  apply le_trans _ (h3 r hr)
  apply add_le_add (le_refl _)
  rw [mul_assoc, ← mul_pow]
  have hr' := hr.1
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (h4 r hr) _) hb.le

theorem exteriorPath_of_halves (hκ : 0 < κ) (hx : DiskGeometry T d X)
    (hu : ExteriorMap L κ T d X U)
    (a : HalfPath κ U (circleMap 0 1 (-T))) (b : HalfPath κ U (circleMap 0 1 T)) :
    ExteriorPath κ T U :=
  (a.chain hκ hx hu).join (b.chain hκ hx hu).reverse

end TetrationEnergy.Single.Contour
