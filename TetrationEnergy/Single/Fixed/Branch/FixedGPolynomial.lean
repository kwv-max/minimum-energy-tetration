import TetrationEnergy.Single.Fixed.Branch.FixedGCoefficients

/-! A polynomial approximation to the reciprocal of the seam derivative.
The factor U removes the apparent singularity at infinity. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

def poly (x : ℝ) (u : ℂ) :=
  (c₀ x : ℂ) + (c₁ x : ℂ)*u + (c₂ x : ℂ)*u^2 + (c₃ x : ℂ)*u^3 +
  (c₄ x : ℂ)*u^4 + (c₅ x : ℂ)*u^5 + (c₆ x : ℂ)*u^6

set_option maxHeartbeats 1200000 in
theorem poly_formula {w u : ℂ} (hw : w^2 = 1-u) {x : ℝ} (hs : Real.sin x ≠ 0) :
    poly x u * u * (x : ℂ) * (Real.sin x : ℂ) =
      2*(cos16 (x*w) - cos16 (x : ℂ)) := by
  have w2 : w^2 = (1-u)^1 := by rw [← hw,← pow_mul]
  have w4 : w^4 = (1-u)^2 := by rw [← hw,← pow_mul]
  have w6 : w^6 = (1-u)^3 := by rw [← hw,← pow_mul]
  have w8 : w^8 = (1-u)^4 := by rw [← hw,← pow_mul]
  have w10 : w^10 = (1-u)^5 := by rw [← hw,← pow_mul]
  have w12 : w^12 = (1-u)^6 := by rw [← hw,← pow_mul]
  have w14 : w^14 = (1-u)^7 := by rw [← hw,← pow_mul]
  have hs' := ofReal_ne_zero.mpr hs
  rw [ofReal_sin] at hs'
  unfold poly c₀ c₁ c₂ c₃ c₄ c₅ c₆ A cos16
  push_cast
  simp only [mul_pow,w2,w4,w6,w8,w10,w12,w14]
  field_simp
  ring

private theorem coeff_term {u : ℂ} {a l r : ℝ} (ha : Box a l r) (n : ℕ) :
    ‖(a : ℂ)*u^n‖ ≤ r*‖u‖^n := by
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ha.positive,norm_pow]
  gcongr
  exact ha.hi

theorem poly_error {L : ℝ} (h : Certificate L) {u : ℂ} (hr : ‖u‖ ≤ 8.6) :
    ‖poly (θ L) u - (1 + (c₁ (θ L) : ℂ)*u)‖ ≤ 0.001 + 0.016*‖u‖^2 := by
  have h0 : ‖(c₀ (θ L) : ℂ) - 1‖ ≤ 0.001 := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact c₀_bound h
  have h2 := coeff_term (u := u) (c₂_bound h) 2
  have h3 := coeff_term (u := u) (c₃_bound h) 3
  have h4 := coeff_term (u := u) (c₄_bound h) 4
  have h5 := coeff_term (u := u) (c₅_bound h) 5
  have h6 := coeff_term (u := u) (c₆_bound h) 6
  rw [show poly (θ L) u - (1 + (c₁ (θ L) : ℂ)*u) =
    (c₀ (θ L) : ℂ) - 1 + (c₂ (θ L) : ℂ)*u^2 + (c₃ (θ L) : ℂ)*u^3 + (c₄ (θ L) : ℂ)*u^4 +
    (c₅ (θ L) : ℂ)*u^5 + (c₆ (θ L) : ℂ)*u^6 by unfold poly;ring]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h0 h2)) h3)) h4)) h5)) h6)).trans ?_
  have hn := sq_nonneg ‖u‖
  linarith only [hn,mul_le_mul_of_nonneg_right hr hn,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) hn,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 3) hn,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 4) hn]

end TetrationEnergy.Single.Fixed.Gluing
