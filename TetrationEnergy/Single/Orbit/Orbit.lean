import TetrationEnergy.Single.Orbit.OrbitAgreement

/-!
# The orbit cover from the two strip weldings

The first extension supplies Shape, the graph and differential estimates
in §5 of WeldingGeometry. The second welding is constructed from the
fixed-point certificate. The physical coordinate W, the Abel function
and the bound in OrbitCover are then obtained without any further
hypotheses on continuation, orbits or growth.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Fixed
open scoped Real

variable {L T : ℝ} {σ : ℂ → ℂ} {h : Certificate L} {u : Weld.Cb}

namespace Shape
variable (s : Shape L T σ)
include s

theorem inside_cover (p : Weld.Inside h u) :
    OrbitCover L T (Maps.X L T σ) (W L T σ (Weld.ψ L u)) :=
  s.cover (inside_sewing h p) (inside_drift h p)

theorem inside_fits (p : Weld.Inside h u) :
    FitsReal (W L T σ (Weld.ψ L u)) (deriv (alpha L T σ (Weld.ψ L u))) :=
  s.W_fits (inside_sewing h p)

theorem inside_circle (p : Weld.Inside h u) :
    BijOn (fun x : ℝ => W L T σ (Weld.ψ L u) x) (Ico (0:ℝ) 1) {z : ℂ | ‖z‖ = 1} :=
  s.W_circle (inside_sewing h p)

/-- With the second fixed point chosen existentially, the quotient and
the real derivative are available directly in the form used by Atlas. -/
theorem quotient :
    ∃ (F : ℂ → ℂ) (D : ℝ → ℝ), OrbitCover L T (Maps.X L T σ) F ∧ FitsReal F D := by
  obtain ⟨u,p⟩ := Weld.inside_exists s.certificate
  exact ⟨_,_,s.inside_cover p,s.inside_fits p⟩

end Shape

end TetrationEnergy.Single.Orbit
