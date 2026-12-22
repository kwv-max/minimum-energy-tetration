import TetrationEnergy.Single.Fixed.FixedNumerics

/-!
# Components of the phase at a principal root

The same positive denominator occurs in both components of the translation
and in its squared length. Eliminating it relates the vertical component
directly to the radial exponent.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

variable {L : ℝ}

theorem phase_norm_pos (h : Root L (θ L)) : 0 < Complex.normSq (β L) := by
  have hp : 0 < (β L).re := by
    rw [beta_re,sub_pos,div_lt_one two_pi_pos]
    linarith only [h.angle.2,pi_pos]
  exact Complex.normSq_pos.mpr fun he => hp.ne' (by rw [he,Complex.zero_re])

theorem phase_horizontal (h : Root L (θ L)) :
    u L = ℓ L / Complex.normSq (β L) := by
  rw [u_eq,beta_re,beta_im,div_left_inj' (phase_norm_pos h).ne']
  ring

theorem phase_vertical (h : Root L (θ L)) :
    δ L = (θ L - (θ L ^ 2 + ℓ L ^ 2) / (2*π)) / Complex.normSq (β L) := by
  rw [delta_eq,beta_re,beta_im,div_left_inj' (phase_norm_pos h).ne']
  ring

theorem phase_norm (h : Root L (θ L)) :
    δ L ^ 2 + u L ^ 2 = (θ L ^ 2 + ℓ L ^ 2) / Complex.normSq (β L) := by
  have hb := phase_norm_pos h
  have he := congrArg Complex.normSq (div_mul_cancel₀ (Λ L) (Complex.normSq_pos.mp hb))
  rw [Complex.normSq_mul] at he
  rw [eq_div_iff hb.ne',add_comm,add_comm (θ L ^ 2)]
  simpa only [δ,u,Λ,Complex.normSq_apply,pow_two] using he

theorem phase_resonance (h : Root L (θ L)) :
    (ν L - 1) * (δ L ^ 2 + u L ^ 2) = 2*π*δ L := by
  have ht : 0 < θ L ^ 2 + ℓ L ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos h.angle.1 _) (sq_nonneg _)
  rw [phase_norm h,phase_vertical h,nu_eq,add_comm (ℓ L ^ 2),
    ← mul_div_assoc,← mul_div_assoc,div_left_inj' (phase_norm_pos h).ne']
  field_simp

theorem phase_horizontal_pos (h : Root L (θ L)) : 0 < u L := by
  rw [phase_horizontal h]
  exact div_pos (log_pos ((one_lt_div h.sine).mpr (sin_lt h.angle.1))) (phase_norm_pos h)

theorem phase_length_pos (h : Root L (θ L)) : 0 < δ L ^ 2 + u L ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (phase_horizontal_pos h) _)

theorem phase_vertical_pos_iff (h : Root L (θ L)) : 0 < δ L ↔ 1 < ν L := by
  rw [← mul_pos_iff_of_pos_left two_pi_pos,← phase_resonance h,
    mul_pos_iff_of_pos_right (phase_length_pos h),sub_pos]

end TetrationEnergy.Single.Fixed
