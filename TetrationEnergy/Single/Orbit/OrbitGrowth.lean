import TetrationEnergy.Single.Orbit.OrbitCost
import TetrationEnergy.Single.Orbit.OrbitInside

/-! A representative for each nonzero value with the precise weight and
corner factors used by the compactness argument. The exponential drift
of the second welding dominates both the disk parameter and the
accumulated derivatives of the seam. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed
open scoped Real

variable {L T B C : ℝ} {σ ψ D : ℂ → ℂ} {z w v : ℂ}

theorem exponent_bound (hp : 4*|z.re| ≤ |(ψ z).re| + C)
    (hv : |v.re| ≤ |z.re| + 0.42 * allowance z)
    (hw : |w.re| ≤ 1.51 * |v.re| + B) :
    (0.1 * allowance z + |w.re|) + (0.1 * allowance z + |w.re|) + (-|(ψ z).re|) ≤
      C + 2*B + 3 := by
  unfold allowance at hv ⊢
  linarith only [hp,hv,hw,abs_nonneg z.re]

def tailCost (T C B : ℝ) :=
  (C * radialCost T)^2 * angularCost T * Real.exp (C + 2*B + 3)

theorem tailCost_pos (hT : T ∈ Ioo (0:ℝ) π) (hC : 0 < C) :
    0 < tailCost T C B :=
  mul_pos (mul_pos (sq_pos_of_pos (mul_pos hC (radial_pos hT))) (angular_pos hT)) (Real.exp_pos _)

theorem expense_bound (hT : T ∈ Ioo (0:ℝ) π) (hp : 4*|z.re| ≤ |(ψ z).re| + C)
    (hv : |v.re| ≤ |z.re| + 0.42 * allowance z)
    (hw : |w.re| ≤ 1.51 * |v.re| + B) :
    ((C * Real.exp (0.1 * allowance z)) * (radialCost T * Real.exp |w.re|))^2 *
      angularCost T * weight (exp (ψ z)) ≤ tailCost T C B := by
  rw [weight_exp,tailCost]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (exponent_bound hp hv hw)) (mul_nonneg (sq_nonneg _) (angular_pos hT).le))
  rw [Real.exp_add,Real.exp_add,Real.exp_add]
  ring

namespace Shape
variable (s : Shape L T σ)
include s

theorem tail_bound (p : Sewing L ψ D) (hd : Drift L ψ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ half L, 5.5 < |z.re| →
      Reached L T (Maps.X L T σ) (W L T σ ψ) K (exp (ψ z)) := by
  obtain ⟨C,hC,hdrift⟩ := hd
  obtain ⟨B,_,hg⟩ := s.window_growth
  refine ⟨tailCost T C B,tailCost_pos s.angle hC,fun z hz ht => ?_⟩
  obtain ⟨v,hv,hh,hr,he,ha⟩ := s.descent p hz ht
  obtain ⟨V,w,a,b,c⟩ := s.hit_window hh
  obtain ⟨hu,hp⟩ := hdrift z hz
  have hl := ha.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
  apply Reached.of_density c.side c.disk_mem
  · rw [c.value,s.W_J ψ (s.hit_U hh),lifted_low _ _ hv.1,exp_low,he]
  · have h₁ := s.density_bound p c hv hh
    have h₂ := mul_le_mul_of_nonneg_right hl (mul_pos (radial_pos s.angle)
      (Real.exp_pos |(Maps.logParam T w).re|)).le
    have h₃ := pow_le_pow_left₀
      (mul_nonneg (norm_nonneg _) (mul_pos (radial_pos s.angle) (Real.exp_pos _)).le) h₂ 2
    have h₄ := h₁.trans (mul_le_mul_of_nonneg_right h₃ (angular_pos s.angle).le)
    have h₅ : 0 ≤ weight (exp (ψ z)) := by rw [weight_exp]; exact (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right h₄ h₅).trans (expense_bound s.angle hp hr (hg c hh))

theorem global_bound (p : Sewing L ψ D) (hd : Drift L ψ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℂ, y ≠ 0 → Reached L T (Maps.X L T σ) (W L T σ ψ) K y := by
  obtain ⟨B,hB,hc⟩ := s.center_bound p
  obtain ⟨C,_,ht⟩ := s.tail_bound p hd
  refine ⟨max B C,hB.trans_le (le_max_left _ _),fun y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := p.exp_bijective.surjOn (show y ∈ ({0}ᶜ : Set ℂ) from hy)
  rcases le_or_gt |z.re| 5.5 with hl|hr
  · exact (hc z hz hl).mono (le_max_left _ _)
  · exact (ht z hz hr).mono (le_max_right _ _)

/-- A complete quotient for any sewn second strip satisfying the drift
estimate. Both properties are proved from Weld.Inside in OrbitInside. -/
theorem cover (p : Sewing L ψ D) (hd : Drift L ψ D) :
    OrbitCover L T (Maps.X L T σ) (W L T σ ψ) where
  diff := s.W_diff p
  ne := fun x _ => W_ne _ _ _ _ x
  reg := fun _ hx => s.W_reg p hx
  periodic := fun _ hx => s.W_periodic ψ hx
  fibers := fun _ hx _ hy => s.W_fibers p hx hy
  bound := s.global_bound p hd

end Shape
end TetrationEnergy.Single.Orbit
