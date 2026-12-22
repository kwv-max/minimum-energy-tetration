import TetrationEnergy.Single.Fixed.FixedNumerics

/-! Common bounds in §§1–3 of WeldingGeometry, with the same conventions
for the real minimum of the seam derivative and for the constant term h₀. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

def gmin (L : ℝ) : ℝ := (θ L / 2) / tan (θ L / 2)

def h₀ (L : ℝ) : ℝ := -log ‖β L‖

theorem gmin_eq {L : ℝ} (h : Root L (θ L)) :
    gmin L = (θ L / 2) * (1 + cos (θ L)) / sin (θ L) := by
  have hh : 0 < θ L / 2 := half_pos h.angle.1
  have hp : θ L / 2 < π / 2 := by linarith only [h.angle.2]
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hp⟩
  have hs := sin_pos_of_pos_of_lt_pi hh (by linarith [pi_pos])
  have hsin : sin (θ L) = 2*sin (θ L/2)*cos (θ L/2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hcos : cos (θ L) = 2*cos (θ L/2)^2 - 1 := by
    rw [← cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [gmin, tan_eq_sin_div_cos, hsin, hcos]
  field_simp
  ring

private theorem two_gmin : Box (gmin (log 2)) 0.899 0.900 := by
  rw [gmin_eq two_bracket.root]
  apply (((two_bracket.theta.div Box.two).mul (Box.one.add two_bracket.cosine)).div
    two_bracket.sine).enclose <;> norm_num

private theorem e_gmin : Box (gmin 1) 0.8463 0.8464 := by
  rw [gmin_eq e_bracket.root]
  apply (((e_bracket.theta.div Box.two).mul (Box.one.add e_bracket.cosine)).div
    e_bracket.sine).enclose <;> norm_num

/-- Numerical input to the real seam and Fourier estimates. -/
structure Certificate (L : ℝ) : Prop where
  root : Root L (θ L)
  m_range : 0 < m L ∧ m L < 1
  Y_range : 1 < Y L ∧ Y L < 1.57
  theta : 1.08 < θ L ∧ θ L < 1.338
  ell : 0.205 < ℓ L ∧ ℓ L < 0.319
  d : 0.78 < (β L).re ∧ (β L).re < 0.84
  norm : 0.622 < Complex.normSq (β L) ∧ Complex.normSq (β L) < 0.686
  horizontal : 0.295 < u L ∧ u L < 0.52
  vertical : 1.28 < δ L ∧ δ L < 1.68
  nu : 4 < ν L
  curvature_end : 0 < 1 / sin (θ L)^2 - 1 / θ L^2 ∧
    1 / sin (θ L)^2 - 1 / θ L^2 < 0.52
  min_range : 0.846 < gmin L ∧ gmin L < 1

theorem two : Certificate (log 2) where
  root := two_bracket.root
  m_range := two_m.strict (by norm_num) (by norm_num)
  Y_range := two_Y.strict (by norm_num) (by norm_num)
  theta := two_bracket.theta.strict (by norm_num) (by norm_num)
  ell := two_ell.strict (by norm_num) (by norm_num)
  d := two_beta_re.strict (by norm_num) (by norm_num)
  norm := two_norm.strict (by norm_num) (by norm_num)
  horizontal := two_u.strict (by norm_num) (by norm_num)
  vertical := two_delta.strict (by norm_num) (by norm_num)
  nu := lt_of_lt_of_le (by norm_num) two_nu.lo
  curvature_end := by
    apply ((Box.one.div two_bracket.sine.sq).sub (Box.one.div two_bracket.theta.sq)
      (by norm_num)).strict <;> norm_num
  min_range := two_gmin.strict (by norm_num) (by norm_num)

theorem e : Certificate 1 where
  root := e_bracket.root
  m_range := e_m.strict (by norm_num) (by norm_num)
  Y_range := e_Y.strict (by norm_num) (by norm_num)
  theta := e_bracket.theta.strict (by norm_num) (by norm_num)
  ell := e_ell.strict (by norm_num) (by norm_num)
  d := e_beta_re.strict (by norm_num) (by norm_num)
  norm := e_norm.strict (by norm_num) (by norm_num)
  horizontal := e_u.strict (by norm_num) (by norm_num)
  vertical := e_delta.strict (by norm_num) (by norm_num)
  nu := lt_of_lt_of_le (by norm_num) e_nu.lo
  curvature_end := by
    apply ((Box.one.div e_bracket.sine.sq).sub (Box.one.div e_bracket.theta.sq)
      (by norm_num)).strict <;> norm_num
  min_range := e_gmin.strict (by norm_num) (by norm_num)

namespace Certificate
variable {L : ℝ}

theorem disk (h : Certificate L) : max (m L) (1 - m L) < Y L :=
  max_lt (h.m_range.2.trans h.Y_range.1) (by linarith [h.m_range.1, h.Y_range.1])

theorem principal (h : Certificate L) :
    Complex.exp ((L : ℂ)*P L) = P L ∧ 0 < (P L).re ∧ (P L).re < 1 ∧
      max (P L).re (1 - (P L).re) < (P L).im ∧ 0 < L*(P L).im ∧ L*(P L).im < π/2 := by
  refine ⟨h.root.fixed, h.m_range.1, h.m_range.2, h.disk, ?_⟩
  change 0 < L*Y L ∧ L*Y L < π/2
  rw [h.root.theta_eq]
  exact ⟨h.root.angle.1, by linarith [h.theta.2, pi_gt_three]⟩

theorem unique (h : Certificate L) :
    ∃! z : ℂ, Complex.exp ((L : ℂ)*z) = z ∧ 0 < z.im ∧ L*z.im < π := by
  refine ⟨P L, ⟨h.root.fixed, zero_lt_one.trans h.Y_range.1, ?_⟩, ?_⟩
  · change L*Y L < π
    rw [h.root.theta_eq]
    exact h.root.angle.2
  · exact fun _ hz => h.root.principal_unique hz.1 hz.2.1 hz.2.2

theorem multiplier (h : Certificate L) : 1 < ‖(L : ℂ)*P L‖ := by
  rw [← h.root.exp_lambda, Complex.norm_exp, one_lt_exp_iff]
  exact lt_trans (by norm_num) h.ell.1

theorem mode_bounds (h : Certificate L) :
    0.295 ≤ u L ∧ u L ≤ 0.52 ∧ 1.28 ≤ δ L ∧ δ L ≤ 1.68 :=
  ⟨h.horizontal.1.le,h.horizontal.2.le,h.vertical.1.le,h.vertical.2.le⟩

theorem lambda_ne (h : Certificate L) : Λ L ≠ 0 := by
  intro hz
  exact h.root.angle.1.ne' (congrArg Complex.im hz)

theorem beta_ne (h : Certificate L) : β L ≠ 0 := by
  intro hz
  have hd := h.d.1
  rw [hz, Complex.zero_re] at hd
  norm_num at hd

theorem height_constant (h : Certificate L) : 0.18 < h₀ L ∧ h₀ L < 0.24 := by
  have hn := h.norm
  rw [← Complex.sq_norm] at hn
  have hp : 0 < ‖β L‖^2 := pow_pos (norm_pos_iff.mpr h.beta_ne) _
  have ha : exp 0.36 ≤ (1.434 : ℝ) := exp_upper (by norm_num) (by norm_num)
    (by norm_num [ePoly])
  have hb : (1.616 : ℝ) ≤ exp 0.48 := exp_lower (by norm_num) (by norm_num)
    (by norm_num [ePoly])
  have hlo : log (‖β L‖^2) < -0.36 := by
    rw [log_lt_iff_lt_exp hp, exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
    exact lt_of_le_of_lt (mul_le_mul hn.2.le ha (exp_pos _).le (by norm_num)) (by norm_num)
  have hhi : -0.48 < log (‖β L‖^2) := by
    rw [lt_log_iff_exp_lt hp, exp_neg, ← one_div, div_lt_iff₀ (exp_pos _)]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul hn.1.le hb (by norm_num) hp.le)
  rw [log_pow, Nat.cast_ofNat] at hlo hhi
  unfold h₀
  constructor <;> linarith only [hlo,hhi]

theorem seam_min (h : Certificate L) : 0.84 < gmin L ∧ -log (gmin L) < 0.17 := by
  have hp : 0 < gmin L := lt_trans (by norm_num) h.min_range.1
  have he : (1.185:ℝ) ≤ exp 0.17 := exp_lower (by norm_num) (by norm_num)
    (by norm_num [ePoly])
  refine ⟨lt_trans (by norm_num) h.min_range.1, ?_⟩
  rw [neg_lt, lt_log_iff_exp_lt hp, exp_neg, ← one_div, div_lt_iff₀ (exp_pos _)]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul h.min_range.1.le he (by norm_num) hp.le)

theorem seam_estimates (h : Certificate L) :
    θ L^2 * 0.52 < 2 ∧ θ L^2 * 0.52 / (6*√3) < 0.091 ∧ 2*ℓ L/0.84 < 0.76 := by
  have hs : (1.73:ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have ht := pow_le_pow_left₀ h.root.angle.1.le h.theta.2.le 2
  refine ⟨by linarith only [ht], ?_, by rw [div_lt_iff₀ (by norm_num)]; linarith only [h.ell.2]⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith only [ht,hs]

theorem strip (h : Certificate L) :
    0.60 < π / D L ∧ π / D L < 0.64 ∧ 1.75 < π - θ L := by
  have ht := h.theta
  have hp := pi_gt_d4
  have hq := pi_lt_d4
  unfold D
  have hd : 0 < 2*π - θ L := by linarith
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  exact ⟨by linarith, by linarith, by linarith⟩

end Certificate
end TetrationEnergy.Single.Fixed
