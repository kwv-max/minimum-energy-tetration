import TetrationEnergy.Single.Fixed.FixedNumerics

/-! Quadratic bounds on the logarithm of the reciprocal sinc and on
the decay of the cosine. The comparisons use functions regular at zero. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

private theorem compare_zero {t : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (ht : 0 ≤ t)
    (hn : ∀ x ∈ Icc 0 t, 0 ≤ f' x) : f 0 ≤ f t := by
  have hm : MonotoneOn f (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hn x (interior_subset hx))
  exact hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem ell_quadratic {t : ℝ} (hp : 0 < t) (ht : t ≤ π/2) :
    0 < log (t / sin t) ∧ log (t / sin t) ≤ t^2 / 4 := by
  have hs := sin_pos_of_pos_of_lt_pi hp (ht.trans_lt (half_lt_self pi_pos))
  refine ⟨log_pos ((one_lt_div hs).mpr (sin_lt hp)),(log_le_iff_le_exp (div_pos hp hs)).mpr ?_⟩
  let f (x : ℝ) := sin x - x * exp (-(x^2/4))
  have hd (x : ℝ) : HasDerivAt f (cos x - (1-x^2/2) * exp (-(x^2/4))) x := by
    have he := (((hasDerivAt_id' x).pow 2).div_const 4).neg.exp
    exact ((hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul he)).congr_deriv (by
      simp only [Pi.neg_apply,Pi.pow_apply]
      ring)
  have h : f 0 ≤ f t := by
    apply compare_zero hd hp.le
    intro x hx
    have hc := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hx.1,
      hx.2.trans ht⟩
    have he : exp (-(x^2/4)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact sub_nonneg.mpr ((mul_le_mul one_sub_sq_div_two_le_cos he
      (exp_pos _).le hc).trans (mul_one _).le)
  have h' : t * exp (-(t^2/4)) ≤ sin t := by simpa [f,sub_nonneg] using h
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h'
  rw [div_le_iff₀ hs,mul_comm]
  exact h'

private theorem sin_sub_mul_cos_nonneg {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ π) :
    0 ≤ sin t - t * cos t := by
  let f (x : ℝ) := sin x - x * cos x
  have hd (x : ℝ) : HasDerivAt f (x * sin x) x := by
    exact ((hasDerivAt_sin x).fun_sub
      ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x))).congr_deriv (by ring)
  have h := compare_zero hd hp fun x hx =>
    mul_nonneg hx.1 (sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans ht))
  simpa [f] using h

theorem cos_lt_exp_of_sq {u d : ℝ} (hd : 0 < d) (hd' : d ≤ π) (hu : u < d^2 / 2) :
    cos d < exp (-u) := by
  let f (x : ℝ) := -(exp (x^2/2) * cos x)
  have hf (x : ℝ) : HasDerivAt f (exp (x^2/2) * (sin x - x * cos x)) x := by
    have he := (((hasDerivAt_id' x).pow 2).div_const 2).exp
    exact (he.fun_mul (hasDerivAt_cos x)).neg.congr_deriv (by
      simp only [Pi.pow_apply]
      ring)
  have h := compare_zero hf hd.le fun x hx =>
    mul_nonneg (exp_pos _).le (sin_sub_mul_cos_nonneg hx.1 (hx.2.trans hd'))
  refine lt_of_le_of_lt ?_ (exp_lt_exp.mpr (neg_lt_neg hu))
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  simpa [f] using h

end TetrationEnergy.Single.Fixed
