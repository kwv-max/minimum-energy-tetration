import TetrationEnergy.Single.Seams.SignWeldFormulas
import TetrationEnergy.Single.Band.BandFinal
import TetrationEnergy.Single.Geometry.MapsAtlas
import TetrationEnergy.Single.Orbit.Orbit

/-!
# The atlas from the actual seam estimates

The first welding supplies the ordered shape, the scalar estimates
and the exterior contour. The second welding supplies the orbit
coordinate. Both exist for each of the two bases.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Filter Topology Real Fixed Contour Warp
variable {L c T d κ : ℝ} {u v : Cb} {σ : ℂ → ℂ} {h : Certificate L}

/-- Assemble the two charts and the regular orbit quotient. -/
theorem ContourResult.atlas (q : ContourResult L T κ σ)
    (s : Orbit.Shape L T σ) (hc : BaseBounds L T d)
    (hk : κ = Y L*d/sin T) (p : Inside h v) :
    Atlas L κ T (β L).re (Fixed.u L) (δ L) (Maps.X L T σ) (Maps.U L T σ)
      (Orbit.W L T σ (ψ L v)) (deriv (Orbit.alpha L T σ (ψ L v))) :=
  q.charts.atlas s.certificate q.radius q.path
    (fun _ hw => s.X_reflect (ball_subset_away _ hw)) s.bottom s.top
    (s.margin hc hk (Maps.upper_of_shape s) (Maps.floor_of_shape s)) s.segment
    (s.inside_cover p) (s.inside_fits p)

abbrev StripAtlas (L : ℝ) (u : Cb) (c : ℝ) (v : Cb) : Prop :=
  Atlas L (kappa L u c) (spanT L u c) (β L).re (Fixed.u L) (δ L)
    (Maps.X L (spanT L u c) (Band.extended L u c))
    (Maps.U L (spanT L u c) (Band.extended L u c))
    (Orbit.W L (spanT L u c) (Band.extended L u c) (ψ L v))
    (deriv (Orbit.alpha L (spanT L u c) (Band.extended L u c) (ψ L v)))

theorem Outside.atlas_two (o : Outside (log 2) u c) (p : Inside Fixed.two v) :
    StripAtlas (log 2) u c v := by
  have s := Band.shape_two o
  exact (o.contour_two s.toOrdered (Band.compatible_two o)).atlas s o.baseBounds_two rfl p

theorem Outside.atlas_e (o : Outside 1 u c) (p : Inside Fixed.e v) :
    StripAtlas 1 u c v := by
  have s := Band.shape_e o
  exact (o.contour_e s.toOrdered (Band.compatible_e o)).atlas s o.baseBounds_e rfl p

theorem Outside.stripAtlas (o : Outside L u c) (hl : L = log 2 ∨ L = 1)
    (p : Inside h v) : StripAtlas L u c v := by
  rcases hl with rfl|rfl
  · exact o.atlas_two p
  · exact o.atlas_e p

/-- All chart and contour data exist with their geometric estimates. -/
theorem stripAtlas_exists (hl : L = log 2 ∨ L = 1) :
    ∃ (u : Cb) (c : ℝ) (v : Cb) (h : Certificate L),
      Outside L u c ∧ Inside h v ∧ Orbit.Shape L (spanT L u c) (Band.extended L u c) ∧
      StripAtlas L u c v := by
  obtain ⟨u,c,o,s,_⟩ := Band.exists_coordinate hl
  obtain ⟨v,p⟩ := inside_exists s.certificate
  exact ⟨u,c,v,s.certificate,o,p,s,o.stripAtlas hl p⟩

theorem atlas_exists (hl : L = log 2 ∨ L = 1) :
    ∃ κ T X U W D, Atlas L κ T (β L).re (Fixed.u L) (δ L) X U W D := by
  obtain ⟨u,c,v,h,_,_,_,q⟩ := stripAtlas_exists hl
  exact ⟨_,_,_,_,_,_,q⟩

theorem Outside.uniform_minimum (o : Outside L u c) (hl : L = log 2 ∨ L = 1)
    (p : Inside h v) (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x =>
      deriv (Orbit.alpha L (spanT L u c) (Band.extended L u c) (ψ L v)) 0 /
      deriv (Orbit.alpha L (spanT L u c) (Band.extended L u c) (ψ L v)) x)
      atTop (Icc 0 1) :=
  (o.stripAtlas hl p).minimum h.root.Lpos h f hf

end TetrationEnergy.Single.Weld
