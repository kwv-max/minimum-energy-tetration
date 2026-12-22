import TetrationEnergy.Single.Contour.ContourMaps
import TetrationEnergy.Single.Seams.SignWeldAxis
import TetrationEnergy.Single.Contour.ContourA16
import TetrationEnergy.Single.Welding.WeldData

/-!
# From the integral equation and the normalized axis to the contour

The scalar axis identities supply all numerical enclosures. The seam
identity and the reciprocal contour follow on any ordered extension
agreeing with the original primitive.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Fixed Contour Warp
open Complex (I)
variable {L c T κ D A a b μ : ℝ} {u : Cb} {σ : ℂ → ℂ}

/-- A version of the chart and contour conclusions using the original
normalization constant κ. -/
structure ContourResult (L T κ : ℝ) (σ : ℂ → ℂ) : Prop where
  welded : Maps.Welded L T σ
  capacity : Maps.capacity L T σ = κ
  radius : 1 < κ
  path : ExteriorPath κ T (Maps.U L T σ)

theorem ContourResult.charts (q : ContourResult L T κ σ) :
    WeldedCharts L κ T (Maps.X L T σ) (Maps.U L T σ) := by
  rw [← q.capacity]
  exact q.welded.charts

theorem ContourResult.actual (q : ContourResult L T κ σ) :
    1 < Maps.capacity L T σ ∧ ExteriorPath (Maps.capacity L T σ) T (Maps.U L T σ) := by
  rw [q.capacity]
  exact ⟨q.radius,q.path⟩

theorem Outside.to_welded (p : Outside L u c)
    (g : Maps.Ordered L T σ) (hi : Maps.Compatible L T (χ L u c) σ)
    (hc : c ∈ Ioo (T+π) (T+2*π)) : Maps.Welded L T σ := by
  refine ⟨g,Maps.SeamGerm.of_inverse g.certificate hi
    (p.vert.chi_continuous p.edges) ?_ p.seam⟩
  simpa [p.path_eq,path] using hc

theorem Outside.contour_of_axis (p : Outside L u c)
    (g : Maps.Ordered L T σ) (hi : Maps.Compatible L T (χ L u c) σ)
    (hc : c ∈ Ioo (T+π) (T+2*π)) (hκ : κ = Y L*d₀ L u c/sin T) (hk : 1 < κ)
    (hr : AxisBounds (χ L u c) (d₀ L u c) a b)
    (hm : SignedData T (d₀ L u c) (m L) (Y L) D A a b μ) :
    ContourResult L T κ σ := by
  have hw := p.to_welded g hi hc
  have he := (g.axisCapacity hi hr).trans hκ.symm
  exact ⟨hw,he,hk,he ▸ hw.signedContour hi hr hm⟩

theorem Outside.compatible (p : Outside L u c)
    (he : EqOn σ (Φ L u c) (closedBand (tau u c) (upper (tau u c)) ∩ Maps.slab T)) :
    Maps.Compatible L T (χ L u c) σ :=
  Maps.compatible_of_extension p.vert p.edges he

theorem Outside.baseBounds_two (p : Outside (log 2) u c) :
    BaseBounds (log 2) (spanT (log 2) u c) (d₀ (log 2) u c) :=
  Or.inl ⟨rfl,Ioo_subset_Icc_self p.axis_two.span,p.axis_two.derivative.1⟩

theorem Outside.baseBounds_e (p : Outside 1 u c) :
    BaseBounds 1 (spanT 1 u c) (d₀ 1 u c) :=
  Or.inr ⟨rfl,Ioo_subset_Icc_self p.axis_e.span,p.axis_e.derivative.1⟩

theorem Outside.allowance_two (p : Outside (log 2) u c) :
    0.070 < allowance (spanT (log 2) u c) (d₀ (log 2) u c)
      (m (log 2)) (Y (log 2)) 0.029 0.025 ∧
    TailMargin (log 2) (kappa (log 2) u c) 0.118 :=
  ⟨Contour.allowance_two (Ioo_subset_Icc_self p.axis_two.span) p.axis_two.derivative.1,
    tailMargin_two p.axis_two.kappa⟩

theorem Outside.allowance_e (p : Outside 1 u c) :
    0.079 < allowance (spanT 1 u c) (d₀ 1 u c) (m 1) (Y 1) 0.056 0.057 ∧
    TailMargin 1 (kappa 1 u c) 0.160 :=
  ⟨Contour.allowance_e (Ioo_subset_Icc_self p.axis_e.span) p.axis_e.derivative.1,
    tailMargin_e p.axis_e.kappa⟩

theorem Outside.contour_two (p : Outside (log 2) u c)
    (g : Maps.Ordered (log 2) (spanT (log 2) u c) σ)
    (hi : Maps.Compatible (log 2) (spanT (log 2) u c) (χ (log 2) u c) σ) :
    ContourResult (log 2) (spanT (log 2) u c) (kappa (log 2) u c) σ := by
  have he := p.axis_two
  have hm := signed_two (Ioo_subset_Icc_self he.span) he.derivative.1
  apply p.contour_of_axis g hi _ rfl _ p.taylor_two hm
  · constructor <;> linarith only [he.height.1,he.height.2,he.span.1,he.span.2,p.tau_zero,pi_gt_three]
  · exact lt_trans (by norm_num) he.kappa

theorem Outside.contour_e (p : Outside 1 u c)
    (g : Maps.Ordered 1 (spanT 1 u c) σ)
    (hi : Maps.Compatible 1 (spanT 1 u c) (χ 1 u c) σ) :
    ContourResult 1 (spanT 1 u c) (kappa 1 u c) σ := by
  have he := p.axis_e
  have hm := signed_e (Ioo_subset_Icc_self he.span) he.derivative.1
  apply p.contour_of_axis g hi _ rfl _ p.taylor_e hm
  · constructor <;> linarith only [he.height.1,he.height.2,he.span.1,he.span.2,p.tau_zero,pi_gt_three]
  · exact lt_trans (by norm_num) he.kappa

end TetrationEnergy.Single.Weld
