import TetrationEnergy.Single.Contour.ContourScalars
import TetrationEnergy.Single.Seams.SignWeldStrip
import TetrationEnergy.Single.Welding.WeldAperture
import TetrationEnergy.Single.Welding.WeldInputs

/-!
# Derivative estimates on the pole line

A13–A15 for the actual inverse strip map. The only auxiliary estimate
needed here is a bound on the slope of the upper seam. We use slightly
sharper J(0) values so the rounded slope bounds 0.060 and 0.098 suffice.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Fixed Contour Warp
variable {L c A B R S M M₂ M₃ α j a q ω r : ℝ} {u : Cb}

def PoleDerivs (L : ℝ) (u : Cb) (c M M₂ M₃ : ℝ) : Prop :=
  ∀ t, ‖deriv (χ L u c) (axis t)‖ ≤ M ∧
    ‖deriv (deriv (χ L u c)) (axis t)‖ ≤ M₂ ∧
    ‖deriv (deriv (deriv (χ L u c))) (axis t)‖ ≤ M₃

namespace Outside
variable (p : Outside L u c)
include p

private theorem corrected (h : Certificate L) (ha : Slant a u) (ha₀ : 0 ≤ a)
    (hα : (β L).arg ≤ α) (hj : J L 0 ≤ j)
    (hA : a*j/3.14159 ≤ A) (hB : a*(α+j/3.14159) ≤ B) :
    (∀ t, h₀ L - A - J L t/2 ≤ (u t).re) ∧
    (∀ t, (u t).re ≤ h₀ L + B - J L t/2) := by
  have hπ : 3.14159 ≤ π := le_trans (by norm_num) Fixed.Box.pi.lo
  have hJ : 0 ≤ J L 0 := (h.J_pos _).le
  have hj₀ := hJ.trans hj
  have ha' : a*J L 0/π ≤ A := le_trans (by gcongr) hA
  have hb' : a*((β L).arg+J L 0/π) ≤ B := le_trans (by gcongr) hB
  constructor
  · intro t
    linarith only [ha',(seam_bounds h p.solved ha t).1]
  · intro t
    linarith only [hb',(seam_bounds h p.solved ha t).2]

private theorem center_norm (h : Certificate L) (t : ℝ)
    (hb : ∀ t, (u t).re ≤ h₀ L + B - J L t/2)
    (hj : J L 0 ≤ j) (hr : π/D L ≤ r)
    (hq : B+j/2*r ≤ q) (hm : exp (h₀ L + q) ≤ M) :
    ‖deriv (χ L u c) (axis t)‖ ≤ M := by
  have hz := axis_flat h t
  have hh := p.stripH_upper h hb (flat_subset _ _ hz)
  rw [show (axis t).im = π by simp [axis],show 2*π-π = π by ring,
    div_mul_eq_mul_div,mul_div_assoc] at hh
  have hJ := h.J_pos 0
  have hd := D_pos h
  have hj₀ := hJ.trans_le hj
  have hjr : J L 0/2 * (π/D L) ≤ j/2*r := by gcongr
  rw [p.inverse_deriv _ hz,Complex.norm_exp]
  refine le_trans (exp_le_exp.mpr ?_) hm
  change (stripH L u c (axis t)).re ≤ _
  linarith only [hh,hjr,hq]

private theorem pole_derivs (h : Certificate L) (ha : Slant a u) (ha₀ : 0 ≤ a)
    (hα : (β L).arg ≤ α) (hj : J L 0 ≤ j)
    (hA : a*j/3.14159 ≤ A) (hB : a*(α+j/3.14159) ≤ B)
    (hr : π/D L ≤ r) (hq : B+j/2*r ≤ q) (hm : exp (h₀ L + q) ≤ M)
    (how : (B+A+j)/2 ≤ ω) (hw : 0 ≤ ω)
    (hc : R ≤ radius L ∧ sin (tilt L) ≤ S) (hR : 0 < R)
    (h₂ : M * (4/3.14159*ω)/R ≤ M₂)
    (h₃ : M * (8/3.14159*ω + (4/3.14159*ω)*(2*S) + (4/3.14159*ω)^2)/R^2 ≤ M₃) :
    PoleDerivs L u c M M₂ M₃ := by
  obtain ⟨hb₁,hb₂⟩ := p.corrected h ha ha₀ hα hj hA hB
  have hb (z) (hz : z ∈ flat (θ L) (2*π)) :
      |(stripH L u c z).re-(h₀ L - A + (h₀ L + B))/2| ≤ ω :=
    (p.stripH_centered h hb₁ hb₂ (flat_subset _ _ hz)).trans (by linarith only [how,hj])
  intro t
  have hM := p.center_norm h t hb₂ hj hr hq hm
  obtain ⟨ht₂,ht₃⟩ := strip_bounds h (p.stripH_analytic h) hb p.inverse_deriv hM hR hc.1 hc.2
  have hπ : 3.14159 ≤ π := le_trans (by norm_num) Fixed.Box.pi.lo
  have hM₀ := (exp_pos _).le.trans hm
  have hS := (tilt_sin h).le.trans hc.2
  refine ⟨hM,ht₂.trans (le_trans ?_ h₂),ht₃.trans (le_trans ?_ h₃)⟩ <;> gcongr

end Outside

theorem Outside.pole_two {u : Cb} {c : ℝ} (p : Outside (log 2) u c)
    (ha : Slant 0.060 u) : PoleDerivs (log 2) u c 1.253 0.029 0.025 := by
  apply p.pole_derivs Fixed.two ha (by norm_num) inputs_two.angle J0_two.le
    (A := 0.00202) (B := 0.00439) _ _ ratio_two _ exp_two
    (ω := 0.0561) _ _ conformal_two <;> norm_num

theorem Outside.pole_e {u : Cb} {c : ℝ} (p : Outside 1 u c)
    (ha : Slant 0.098 u) : PoleDerivs 1 u c 1.353 0.056 0.057 := by
  apply p.pole_derivs Fixed.e ha (by norm_num) inputs_e.angle J0_e.le
    (A := 0.00521) (B := 0.01152) _ _ ratio_e _ exp_e
    (ω := 0.0918) _ _ conformal_e <;> norm_num

end TetrationEnergy.Single.Weld
