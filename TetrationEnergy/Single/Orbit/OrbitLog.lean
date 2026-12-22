import TetrationEnergy.Single.Orbit.OrbitExit

/-!
# The logarithm of the projection on the union of the two strips

The high part has a unique predecessor in X. The two formulas for the
logarithm agree on all of Y below θ, so the change of formula at θ
requires no further extension of the second welding.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology
open scoped Real ComplexConjugate

variable {L T : ℝ} {σ ψ D : ℂ → ℂ} {z w : ℂ}

def back (L : ℝ) := Function.invFunOn (advance L) zone

def lower (L : ℝ) (z : ℂ) := if z.im < θ L then z else back L z

def lifted (L : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :=
  if z.im < θ L then low L ψ z else low L ψ (back L z) + period

theorem back_advance (h : Certificate L) (hz : z ∈ zone) :
    back L (advance L z) = z :=
  (advance_injective h).leftInvOn_invFunOn hz

theorem back_deriv (h : Certificate L) (hz : z ∈ zone) :
    HasStrictDerivAt (back L) (deriv (G L) z)⁻¹ (advance L z) := by
  apply (advance_deriv h hz).to_local_left_inverse (h.G_deriv_ne (zone_chart hz))
  filter_upwards [zone_open.eventually_mem hz] with v hv using back_advance h hv

theorem lifted_low (L : ℝ) (ψ : ℂ → ℂ) (hz : z.im < θ L) :
    lifted L ψ z = low L ψ z := if_pos hz

theorem lifted_eventually_low (L : ℝ) (ψ : ℂ → ℂ) (hz : z.im < θ L) :
    lifted L ψ =ᶠ[𝓝 z] low L ψ := by
  filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hz)]
    with v hv using lifted_low L ψ hv

theorem exp_lifted (L : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    exp (lifted L ψ z) = exp (ψ (landing L (lower L z))) := by
  unfold lifted lower
  split
  · exact exp_low _ _ _
  · rw [period,Complex.exp_periodic,exp_low]

theorem lifted_advance (h : Certificate L) (ψ : ℂ → ℂ) (hz : z ∈ basin L) :
    lifted L ψ (advance L z) = lifted L ψ z + period := by
  have hm := basin_zone h hz
  rw [lifted_low L ψ hz.1]
  rcases lt_or_ge z.im 0 with hn|hp
  · rw [lifted_low L ψ (advance_below h hm hn),low_step h ψ hz hn,sub_add_cancel]
  · rw [lifted,if_neg (advance_above h hm hp).not_gt,back_advance h hm]

theorem lifted_self (h : Certificate L) (ψ : ℂ → ℂ) (hz : z ∈ half L) :
    lifted L ψ z = ψ z := (lifted_low L ψ hz.2).trans (low_self h ψ hz)

namespace Shape
variable (s : Shape L T σ)
include s

theorem back_Y (hz : z ∈ regionY σ T) :
    back L z ∈ regionX σ T ∧ advance L (back L z) = z := by
  obtain ⟨x,hx,rfl⟩ := s.advance_X.surjOn hz
  rw [back_advance s.certificate (s.U_zone (s.subX hx))]
  exact ⟨hx,rfl⟩

theorem high_back (hz : z ∈ regionU σ T) (hi : θ L ≤ z.im) : back L z ∈ half L := by
  obtain ⟨hx,he⟩ := s.back_Y (s.high_Y hz hi)
  refine ⟨le_of_not_gt fun hn => ?_,s.X_below hx⟩
  have hm := advance_below s.certificate (s.U_zone (s.subX hx)) hn
  exact hi.not_gt (by rwa [he] at hm)

theorem lower_mem (hz : z ∈ regionU σ T) :
    lower L z ∈ regionU σ T ∧ lower L z ∈ basin L := by
  rw [lower]
  split
  · exact ⟨hz,s.U_basin hz (by assumption)⟩
  · rename_i hi
    have hm := (s.back_Y (s.high_Y hz (le_of_not_gt hi))).1
    exact ⟨s.subX hm,s.X_basin hm⟩

theorem lifted_Y (ψ : ℂ → ℂ) (hz : z ∈ regionY σ T) :
    lifted L ψ z = low L ψ (back L z) + period := by
  obtain ⟨hx,he⟩ := s.back_Y hz
  exact (congrArg (lifted L ψ) he.symm).trans
    ((lifted_advance s.certificate ψ (s.X_basin hx)).trans
      (congrArg (· + period) (lifted_low _ _ (s.X_below hx))))

theorem lifted_deriv_Y (p : Sewing L ψ D) (hz : z ∈ regionY σ T) :
    HasDerivAt (lifted L ψ) (deriv (low L ψ) (back L z) * (deriv (G L) (back L z))⁻¹) z := by
  obtain ⟨hx,he⟩ := s.back_Y hz
  have hb := back_deriv s.certificate (s.U_zone (s.subX hx))
  rw [he] at hb
  have hd := (p.low_regular s.certificate (s.X_basin hx)).1.hasDerivAt
  apply ((hd.comp z hb.hasDerivAt).add_const period).congr_of_eventuallyEq
  filter_upwards [s.openY.eventually_mem hz] with v hv using s.lifted_Y ψ hv

theorem lifted_regular (p : Sewing L ψ D) (hz : z ∈ regionU σ T) :
    DifferentiableAt ℂ (lifted L ψ) z ∧ deriv (lifted L ψ) z ≠ 0 := by
  rcases lt_or_ge z.im (θ L) with hi|hi
  · obtain ⟨hd,hn⟩ := p.low_regular s.certificate (s.U_basin hz hi)
    have he := lifted_eventually_low L ψ hi
    exact ⟨hd.congr_of_eventuallyEq he,he.deriv_eq.trans_ne hn⟩
  · have hy := s.high_Y hz hi
    have hd := s.lifted_deriv_Y p hy
    have hx := (s.back_Y hy).1
    rw [hd.deriv]
    exact ⟨hd.differentiableAt,mul_ne_zero (p.low_regular s.certificate (s.X_basin hx)).2
      (inv_ne_zero (s.certificate.G_deriv_ne (zone_chart (s.U_zone (s.subX hx)))))⟩

theorem lifted_reflect (p : Sewing L ψ D) (hz : z ∈ regionU σ T) :
    lifted L ψ (-conj z) = -conj (lifted L ψ z) := by
  rcases lt_or_ge z.im (θ L) with hi|hi
  · rw [lifted_low _ _ (show (-conj z).im < θ L by simpa),lifted_low _ _ hi,
      p.low_reflect s.certificate (s.U_basin hz hi)]
  obtain ⟨hx,he⟩ := s.back_Y (s.high_Y hz hi)
  have hm := s.X_basin hx
  have hv := advance_reflect s.certificate (basin_zone s.certificate hm)
  rw [he] at hv
  rw [← hv,lifted_advance s.certificate ψ (basin_reflect hm),
    lifted_low _ _ (basin_reflect hm).1,p.low_reflect s.certificate hm,
    s.lifted_Y _ (s.high_Y hz hi)]
  simp [period,map_ofNat]
  ring

theorem compare (p : Sewing L ψ D) (hz : z ∈ regionU σ T) (hw : w ∈ regionU σ T)
    (he : exp (lifted L ψ z) = exp (lifted L ψ w)) :
    Route L (lower L z) (lower L w) ∨ Route L (lower L w) (lower L z) := by
  obtain ⟨hz',qz⟩ := landing_spec s.certificate (s.lower_mem hz).2
  obtain ⟨hw',qw⟩ := landing_spec s.certificate (s.lower_mem hw).2
  rw [exp_lifted,exp_lifted] at he
  rw [p.exp_bijective.injOn hz' hw' he] at qz
  exact qz.comparable s.certificate qw

end Shape
end TetrationEnergy.Single.Orbit
