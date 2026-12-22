import TetrationEnergy.Single.Fixed.FixedSeam

/-! Uniform and exponential estimates on the real seam.
A bound on F' up to the endpoint suffices for the tails. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

theorem q_bound (x : ℝ) : 1-p x < exp (-x) := by
  rw [← p_neg,p,div_lt_iff₀ (by positivity)]
  nlinarith only [sq_pos_of_pos (exp_pos (-x))]

namespace Certificate
variable {L : ℝ}

theorem Jprime_bound (h : Certificate L) (x : ℝ) :
    |Jprime L x| ≤ θ L^2 * 0.52 * (p x * (1-p x) * |2*p x-1|) := by
  have hc := h.slope_difference (Ioo_subset_Ioc_self (h.a_mem x))
    (Ioo_subset_Ioc_self (h.b_mem x))
  have hab : a L x - b L x = θ L * (2*p x - 1) := by unfold a b; ring
  rw [hab, abs_mul, abs_of_pos h.theta_mem.1] at hc
  rw [Jprime, abs_mul, abs_of_pos (h.velocity_pos x)]
  refine (mul_le_mul_of_nonneg_left hc (h.velocity_pos x).le).trans_eq ?_
  unfold velocity
  ring

theorem Jprime_sup (h : Certificate L) (x : ℝ) : |Jprime L x| < 0.091 := by
  refine (h.Jprime_bound x).trans_lt ?_
  have he := mul_le_mul_of_nonneg_left (logistic_factor (p x))
    (show 0 ≤ θ L^2 * 0.52 by positivity)
  rw [← mul_div_assoc,mul_one] at he
  exact he.trans_lt h.seam_estimates.2.1

theorem Jprime_tail (h : Certificate L) (x : ℝ) : |Jprime L x| < 2*exp (-x) := by
  have hp := p_pos x
  have hq := q_pos x
  have hs : |2*p x-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hf : p x*(1-p x)*|2*p x-1| ≤ exp (-x) := by
    exact (mul_le_of_le_one_right (mul_pos hp hq).le hs).trans
      ((mul_le_of_le_one_left hq.le (sub_pos.mp hq).le).trans (q_bound x).le)
  exact (h.Jprime_bound x).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf (by positivity))
      (mul_lt_mul_of_pos_right h.seam_estimates.1 (exp_pos _)))

theorem F_endpoint (h : Certificate L) : F (θ L) = -ℓ L := by
  rw [F,ℓ,sinc_of_ne_zero h.theta_mem.1.ne',← log_inv, inv_div]

theorem F_diff (h : Certificate L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ θ L) :
    0 < F s - F t ∧ F s - F t ≤ (t - s) / θ L := by
  have hm : Icc s t ⊆ Ico 0 (π/2) := fun _ hx =>
    ⟨hs.trans hx.1, (hx.2.trans ht).trans_lt h.theta_mem.2⟩
  have hn : Ioo s t ⊆ Ioo 0 (π/2) := fun _ hx =>
    ⟨hs.trans_lt hx.1, (hx.2.le.trans ht).trans_lt h.theta_mem.2⟩
  have hp := h.theta_mem.1
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F slopeF hst
    (F_continuous.mono hm) (fun _ hx => F_deriv (hn hx))
  have hd := slopeF_decreasing.antitoneOn (hn hc) h.theta_mem (hc.2.le.trans ht)
  have hc' := cos_pos_of_mem_Ioo (show θ L ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], h.theta_mem.2⟩)
  have hlo : -(1/θ L) ≤ slopeF (θ L) := by
    unfold slopeF
    linarith only [div_pos hc' h.root.sine]
  have hk := mul_le_mul_of_nonneg_right (hlo.trans hd) (sub_pos.mpr hst).le
  rw [eq_div_iff (sub_pos.mpr hst).ne'] at he
  refine ⟨sub_pos.mpr (F_decreasing (hm (left_mem_Icc.mpr hst.le))
    (hm (right_mem_Icc.mpr hst.le)) hst), ?_⟩
  rw [div_eq_mul_one_div]
  linarith only [he,hk]

theorem seam_tail (h : Certificate L) (x : ℝ) :
    0 < g L x - x + ℓ L ∧ g L x - x + ℓ L < 2*exp (-x) ∧ |J L x| < exp (-x) := by
  have ha := h.a_mem x
  have hb := h.b_mem x
  have hd := h.F_diff ha.1.le ha.2 le_rfl
  have he := h.F_diff (le_refl 0) hb.1 hb.2.le
  have hv : θ L - a L x = b L x := by linarith only [a_add_b L x]
  rw [hv, h.F_endpoint] at hd
  rw [F_zero, sub_zero] at he
  have hq : b L x / θ L < exp (-x) := by
    rw [b,mul_div_cancel_left₀ _ h.theta_mem.1.ne']
    exact q_bound x
  rw [h.g_formula, abs_of_pos (h.J_pos x), J, h.F_endpoint]
  exact ⟨by linarith only [hd.1, he.1], by linarith only [hd.2, he.2, hq],
    by linarith only [hd.2, he.1, hq]⟩

theorem J_decay (h : Certificate L) (x : ℝ) :
    |J L x| < 2*exp (-|x|) ∧ |Jprime L x| < 2*exp (-|x|) := by
  have he : |J L x| < exp (-|x|) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact (h.seam_tail x).2.2
    · rw [abs_of_nonpos hx, ← J_even L x]
      exact (h.seam_tail (-x)).2.2
  refine ⟨he.trans (by linarith only [exp_pos (-|x|)]), ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact h.Jprime_tail x
  · rw [abs_of_nonpos hx, ← abs_neg (Jprime L x), ← Jprime_odd]
    exact h.Jprime_tail (-x)

theorem J_by_deficit (h : Certificate L) (x : ℝ) :
    J L x ≤ (1 - deriv (g L) x) / 0.84 := by
  have hd := h.derivative_bounds x
  have hp : 0 < deriv (g L) x := lt_trans (by norm_num) hd.1
  have he : J L x ≤ (deriv (g L) x)⁻¹ - 1 := by
    rw [h.J_eq, ← log_inv]
    exact log_le_sub_one_of_pos (inv_pos.mpr hp)
  have hh : (deriv (g L) x)⁻¹ - 1 = (1 - deriv (g L) x) / deriv (g L) x := by
    field_simp
  exact he.trans (hh.le.trans (div_le_div_of_nonneg_left
    (sub_nonneg.mpr hd.2.le) (by norm_num) hd.1.le))

end Certificate
end TetrationEnergy.Single.Fixed
