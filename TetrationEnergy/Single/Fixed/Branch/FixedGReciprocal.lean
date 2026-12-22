import TetrationEnergy.Single.Fixed.Branch.FixedGPolynomial

/-! A uniform quadratic error bound in `U` for the inverse derivative. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Certificate
open Complex Gluing
variable {z : ℂ} {L : ℝ}

theorem G_reciprocal (h : Certificate L) (hc : Chart z) :
    (deriv (G L) z)⁻¹ * U z * (θ L : ℂ) * (Real.sin (θ L) : ℂ) =
      2*(cos ((θ L : ℂ)*W z) - cos (θ L : ℂ)) := by
  have hd : (θ L : ℂ)*W z = X L z - Yc L z := by rw [W,X,Yc,mul_sub]
  have hd' : cos ((θ L : ℂ)*W z) - cos (θ L : ℂ) =
      2*sin (X L z)*sin (Yc L z) := by
    rw [hd,← XY_sum hc L,cos_sub,cos_add]
    ring
  rw [hd',h.G_deriv_eq hc,inv_div,U]
  have hs := ofReal_ne_zero.mpr h.root.sine.ne'
  field_simp [h.theta_ne,hc.p_ne,hc.q_ne]
  ring

theorem G_reciprocal_bound (h : Certificate L) (hs : |z.im| ≤ 2.43) (ht : |z.re| ≤ 3) :
    ‖(deriv (G L) z)⁻¹ - (1 + (c₁ (θ L) : ℂ)*U z)‖ ≤ 0.01 + 0.016*‖U z‖^2 := by
  let D := (deriv (G L) z)⁻¹
  have hc := strip_chart hs
  have hr : ‖(θ L : ℂ)*W z‖ ≤ 3.7 := by
    rw [norm_mul,h.theta_norm]
    exact (mul_le_mul h.theta.2.le (W_wide hs) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have he := (norm_sub_le _ _).trans (add_le_add (cosine_error hr)
    (cosine_error (z := (θ L : ℂ)) (by rw [h.theta_norm]; linarith only [h.theta.2])))
  have hd : ‖(D - poly (θ L) (U z)) * U z * (θ L : ℂ) * (Real.sin (θ L) : ℂ)‖ ≤
      2 * (0.00012 + 0.00012) := by
    unfold D
    rw [sub_mul,sub_mul,sub_mul,h.G_reciprocal hc,poly_formula (W_sq hc.ne) h.root.sine.ne',
      ← mul_sub,sub_sub_sub_comm,norm_mul,Complex.norm_two]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  rw [norm_mul,norm_mul,norm_mul,h.theta_norm,norm_real,Real.norm_eq_abs,
    abs_of_pos h.root.sine] at hd
  have hk : 0.75 ≤ Real.sin (θ L) := by
    have hh := (div_le_iff₀ h.root.sine).mp (A_bound h).hi
    linarith only [hh,h.theta.1]
  have he' : ‖D - poly (θ L) (U z)‖ ≤ 0.009 := by
    have hp : 0.09 * 1.08 * 0.75 ≤ ‖U z‖ * θ L * Real.sin (θ L) :=
      mul_le_mul (mul_le_mul (U_compact hc ht) h.theta.1.le (by norm_num) (norm_nonneg _))
        hk (by norm_num) (mul_nonneg (norm_nonneg _) h.root.angle.1.le)
    linarith only [hd,mul_le_mul_of_nonneg_left hp (norm_nonneg (D - poly (θ L) (U z)))]
  exact (norm_sub_le_norm_sub_add_norm_sub D (poly (θ L) (U z)) _).trans
    ((add_le_add he' (poly_error h (U_wide hs))).trans (by linarith))

end TetrationEnergy.Single.Fixed.Certificate
