import TetrationEnergy.GaussianArc

/-! Integrate the two factors of decay on one end of the cylinder.
The exponent ν is real. All constants in the integral estimate are explicit. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Welding
open MeasureTheory Real Set

/-- The change of log-coordinate subtracts one from the real exponent. -/
theorem end_exponent {Λ : ℂ} (hΛ : Λ ≠ 0) :
    let p := (2 * Real.pi : ℂ) * Complex.I
    let β := 1 - Λ / p
    (p / (Λ/β)).re = 2 * Real.pi * Λ.im / Complex.normSq Λ - 1 := by
  let p := (2 * Real.pi : ℂ) * Complex.I
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have he : p / (Λ / (1 - Λ / p)) = p / Λ - 1 := by
    rw [div_div_eq_mul_div]
    field_simp
  change (p / (Λ / (1 - Λ / p))).re = _
  rw [he, Complex.sub_re, Complex.div_re]
  simp [p]

theorem exp_envelope {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    t ^ a ≤ (a / c) ^ a * exp (c*t) := by
  have h : c*t/a ≤ exp (c*t/a) := by linarith [add_one_le_exp (c*t/a)]
  have z : 0 ≤ c*t/a := by positivity
  calc
    _ = (a / c * (c*t/a)) ^ a := by rw [show a / c * (c*t/a) = t by field_simp]
    _ = (a / c) ^ a * (c*t/a) ^ a := mul_rpow (by positivity) z
    _ ≤ (a / c) ^ a * (exp (c*t/a)) ^ a :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow z h ha.le) (by positivity)
    _ = _ := by rw [← Real.exp_mul, div_mul_cancel₀ (c*t) ha.ne']

theorem linear_mass (b : ℝ) :
    (∫ r in Icc (0:ℝ) 1, b * exp (-(b*r))) ≤ 1 := by
  let f (r : ℝ) := -exp (-(b*r))
  have hd (r : ℝ) : HasDerivAt f (b * exp (-(b*r))) r := by
    have h := (((hasDerivAt_id' r).const_mul b).neg.exp).neg
    convert h using 1 <;> try rfl
    simp only [Pi.neg_apply]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((show Continuous (fun r : ℝ => b * exp (-(b*r))) by fun_prop).intervalIntegrable _ _)]
  simp only [f, mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith [Real.exp_pos (-b)]

/-- A positive shift of the radial exponent also improves the final exponent.
The order x can be any positive real. -/
theorem seam_gain {x c ν M : ℝ} {F : ℝ → ℂ}
    (hx : 0 < x) (hc : 0 < c) (hν : 3 < ν) (hM : 0 ≤ M)
    (hi : IntegrableOn F (Icc 0 1))
    (h : ∀ r ∈ Icc (0:ℝ) 1, ‖F r‖ * x ^ ν * exp (2*c*x*r) ≤ M * r ^ (ν-3)) :
    ‖∫ r in Icc (0:ℝ) 1, F r‖ * x ^ (2*(ν-1)) ≤ M * ((ν-3)/c) ^ (ν-3) / c := by
  let a := ν - 3
  have ha : 0 < a := sub_pos.mpr hν
  have hx' : x ^ (2*(ν-1)) = x ^ ν * x ^ a * x := by
    rw [show 2*(ν-1) = ν+a+1 by unfold a; ring, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  let B := M * (a/c) ^ a / c
  have hB : 0 ≤ B := by unfold B; positivity
  let b := c*x
  have pt (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ‖F r‖ * x ^ (2*(ν-1)) ≤ B * (b * exp (-(b*r))) := by
    apply le_of_mul_le_mul_right _ (exp_pos (2*c*x*r))
    calc
      _ = (‖F r‖ * x ^ ν * exp (2*c*x*r)) * (x ^ a * x) := by rw [hx']; ring
      _ ≤ M * r ^ a * (x ^ a * x) := mul_le_mul_of_nonneg_right (h r hr) (by positivity)
      _ = M * (x*r) ^ a * x := by rw [Real.mul_rpow hx.le hr.1]; ring
      _ ≤ M * ((a/c) ^ a * exp (c*(x*r))) * x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_envelope ha hc (mul_nonneg hx.le hr.1)) hM) hx.le
      _ = _ := by
        rw [mul_assoc B, mul_assoc b, ← Real.exp_add,
            show -(b*r)+2*c*x*r = c*(x*r) by unfold b; ring]
        unfold B b
        field_simp
  have h1 : IntegrableOn (fun r => ‖F r‖ * x ^ (2*(ν-1))) (Icc 0 1) := hi.norm.mul_const _
  have h2 : IntegrableOn (fun r => B * (b * exp (-(b*r)))) (Icc 0 1) :=
    (show Continuous (fun r => B * (b * exp (-(b*r)))) by fun_prop).continuousOn.integrableOn_Icc
  have he := setIntegral_mono_on h1 h2 measurableSet_Icc pt
  rw [integral_mul_const, integral_const_mul] at he
  exact (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
    (show 0 ≤ x ^ (2*(ν-1)) by positivity)).trans
      (he.trans (mul_le_of_le_one_right hB (linear_mass b)))

end TetrationEnergy.Welding
