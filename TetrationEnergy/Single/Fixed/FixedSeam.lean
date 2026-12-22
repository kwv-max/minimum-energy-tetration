import TetrationEnergy.Single.Fixed.FixedCurvature

/-! The real seam g, its logarithmic derivative J and their pointwise
estimates. All arguments here are real, so no logarithm branch is needed. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

def p (x : ℝ) : ℝ := exp x / (1+exp x)
def a (L x : ℝ) : ℝ := θ L * p x
def b (L x : ℝ) : ℝ := θ L * (1-p x)
def velocity (L x : ℝ) : ℝ := θ L * p x * (1-p x)
def g (L x : ℝ) : ℝ := log (sin (a L x) / sin (b L x))
def J (L x : ℝ) : ℝ := F (a L x) + F (b L x) - F (θ L)
def Jprime (L x : ℝ) : ℝ := velocity L x * (slopeF (a L x) - slopeF (b L x))

theorem p_pos (x : ℝ) : 0 < p x := by unfold p; positivity

theorem q_pos (x : ℝ) : 0 < 1-p x := by
  rw [sub_pos, p, div_lt_iff₀ (by positivity)]
  linarith

theorem p_neg (x : ℝ) : p (-x) = 1 - p x := by
  rw [p, p, exp_neg]
  field_simp
  ring

theorem p_deriv (x : ℝ) : HasDerivAt p (p x*(1-p x)) x := by
  refine ((hasDerivAt_exp x).fun_div ((hasDerivAt_exp x).const_add 1)
    (show 1+exp x ≠ 0 by positivity)).congr_deriv ?_
  unfold p
  field_simp

theorem a_add_b (L x : ℝ) : a L x + b L x = θ L := by
  unfold a b
  ring

theorem a_neg (L x : ℝ) : a L (-x) = b L x := by simp [a,b,p_neg]

theorem b_neg (L x : ℝ) : b L (-x) = a L x := by simp [a,b,p_neg]

theorem a_deriv (L x : ℝ) : HasDerivAt (a L) (velocity L x) x := by
  refine ((p_deriv x).const_mul (θ L)).congr_deriv ?_
  rw [velocity, mul_assoc]

theorem b_deriv (L x : ℝ) : HasDerivAt (b L) (-velocity L x) x := by
  refine (((p_deriv x).const_sub 1).const_mul (θ L)).congr_deriv ?_
  rw [velocity, mul_neg, mul_assoc]

@[simp] theorem g_zero (L : ℝ) : g L 0 = 0 := by
  have he : a L 0 = b L 0 := by norm_num [a,b,p]
  rw [g,he]
  by_cases hz : sin (b L 0) = 0
  · simp [hz]
  · rw [div_self hz,log_one]

theorem g_odd (L x : ℝ) : g L (-x) = -g L x := by
  rw [g,g,a_neg,b_neg,← log_inv, inv_div]

theorem J_even (L x : ℝ) : J L (-x) = J L x := by
  rw [J,J,a_neg,b_neg,add_comm]

theorem Jprime_odd (L x : ℝ) : Jprime L (-x) = -Jprime L x := by
  rw [Jprime,Jprime,a_neg,b_neg,velocity,velocity,p_neg]
  ring

namespace Certificate
variable {L : ℝ}

theorem a_mem (h : Certificate L) (x : ℝ) : a L x ∈ Ioo 0 (θ L) := by
  refine ⟨mul_pos h.theta_mem.1 (p_pos x), ?_⟩
  exact mul_lt_of_lt_one_right h.theta_mem.1 (sub_pos.mp (q_pos x))

theorem b_mem (h : Certificate L) (x : ℝ) : b L x ∈ Ioo 0 (θ L) := by
  rw [← a_neg]
  exact h.a_mem _

theorem a_half (h : Certificate L) (x : ℝ) : a L x ∈ Ioo 0 (π/2) :=
  ⟨(h.a_mem x).1,(h.a_mem x).2.trans h.theta_mem.2⟩

theorem b_half (h : Certificate L) (x : ℝ) : b L x ∈ Ioo 0 (π/2) :=
  ⟨(h.b_mem x).1,(h.b_mem x).2.trans h.theta_mem.2⟩

theorem a_sin (h : Certificate L) (x : ℝ) : 0 < sin (a L x) :=
  sin_pos_of_pos_of_lt_pi (h.a_mem x).1 ((h.a_mem x).2.trans h.root.angle.2)

theorem b_sin (h : Certificate L) (x : ℝ) : 0 < sin (b L x) :=
  sin_pos_of_pos_of_lt_pi (h.b_mem x).1 ((h.b_mem x).2.trans h.root.angle.2)

theorem velocity_pos (h : Certificate L) (x : ℝ) : 0 < velocity L x :=
  mul_pos (h.a_mem x).1 (q_pos x)

theorem velocity_eq (h : Certificate L) (x : ℝ) : velocity L x = a L x * b L x / θ L := by
  unfold velocity a b
  field_simp [h.theta_mem.1.ne']

theorem a_div_b (h : Certificate L) (x : ℝ) : a L x / b L x = exp x := by
  rw [div_eq_iff (h.b_mem x).1.ne']
  unfold a b p
  field_simp
  ring

theorem g_formula (h : Certificate L) (x : ℝ) : g L x = x + F (a L x) - F (b L x) := by
  have ha := (h.a_mem x).1
  have hb := (h.b_mem x).1
  have hx : log (a L x) - log (b L x) = x := by
    rw [← log_div ha.ne' hb.ne', h.a_div_b, log_exp]
  rw [g, F, F, sinc_of_ne_zero ha.ne', sinc_of_ne_zero hb.ne',
    log_div (h.a_sin x).ne' (h.b_sin x).ne', log_div (h.a_sin x).ne' ha.ne',
    log_div (h.b_sin x).ne' hb.ne']
  linarith only [hx]

theorem g_deriv (h : Certificate L) (x : ℝ) :
    HasDerivAt (g L) (velocity L x * sin (θ L) / (sin (a L x)*sin (b L x))) x := by
  have ha := h.a_sin x
  have hb := h.b_sin x
  have hd := ((a_deriv L x).sin.fun_div (b_deriv L x).sin hb.ne').log (div_pos ha hb).ne'
  refine hd.congr_deriv ?_
  rw [← a_add_b L x, sin_add]
  field_simp
  ring

theorem exp_neg_J (h : Certificate L) (x : ℝ) :
    exp (-J L x) = velocity L x * sin (θ L) / (sin (a L x)*sin (b L x)) := by
  have ha := (h.a_mem x).1
  have hb := (h.b_mem x).1
  have ht := h.theta_mem.1
  rw [J, F, F, F, exp_neg, exp_sub, exp_add,
    exp_log (sinc_positive (Ioo_subset_Ico_self (h.a_half x))),
    exp_log (sinc_positive (Ioo_subset_Ico_self (h.b_half x))),
    exp_log (sinc_positive (Ioo_subset_Ico_self h.theta_mem)),
    sinc_of_ne_zero ha.ne', sinc_of_ne_zero hb.ne', sinc_of_ne_zero ht.ne',h.velocity_eq]
  field_simp [h.a_sin x, h.b_sin x, h.root.sine]

theorem J_eq (h : Certificate L) (x : ℝ) : J L x = -log (deriv (g L) x) := by
  rw [(h.g_deriv x).deriv, ← h.exp_neg_J, log_exp, neg_neg]

theorem J_deriv (h : Certificate L) (x : ℝ) : HasDerivAt (J L) (Jprime L x) x := by
  have ha := (F_deriv (h.a_half x)).comp x (a_deriv L x)
  have hb := (F_deriv (h.b_half x)).comp x (b_deriv L x)
  refine ((ha.fun_add hb).sub_const (F (θ L))).congr_deriv ?_
  unfold Jprime
  ring

theorem J_pos (h : Certificate L) (x : ℝ) : 0 < J L x := by
  have ha := (h.a_mem x).1
  have hb := (h.b_mem x).1
  have hs := h.a_sin x
  have ht := h.b_sin x
  have he : exp (-J L x) = 1 + velocity L x * (slopeF (a L x) + slopeF (b L x)) := by
    rw [h.exp_neg_J,h.velocity_eq,← a_add_b L x, sin_add,slopeF,slopeF]
    field_simp
    ring
  have hl := mul_neg_of_pos_of_neg (h.velocity_pos x)
    (add_neg (slopeF_neg (h.a_half x)) (slopeF_neg (h.b_half x)))
  have he' : exp (-J L x) < 1 := by linarith only [he,hl]
  exact neg_neg_iff_pos.mp (exp_lt_one_iff.mp he')

theorem g_deriv_zero (h : Certificate L) : deriv (g L) 0 = gmin L := by
  have ha : a L 0 = θ L/2 := by norm_num [a,p]; ring
  have hb : b L 0 = θ L/2 := by norm_num [b,p]; ring
  have hs := h.a_sin 0
  rw [ha] at hs
  have hc : 0 < cos (θ L / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [h.theta_mem.1,pi_pos],by linarith [h.theta_mem.2,pi_pos]⟩
  have hsin : sin (θ L) = 2*sin (θ L/2)*cos (θ L/2) := by
    rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero]
  rw [(h.g_deriv 0).deriv,h.velocity_eq,ha,hb,gmin,tan_eq_sin_div_cos,hsin]
  field_simp [h.theta_mem.1.ne']

theorem Jprime_nonpos (h : Certificate L) {x : ℝ} (hx : 0 ≤ x) : Jprime L x ≤ 0 := by
  have he : 1-p x ≤ p x := by
    have hp := one_le_exp_iff.mpr hx
    rw [sub_le_iff_le_add, p, ← add_div, le_div_iff₀ (by positivity)]
    linarith
  have hba : b L x ≤ a L x := mul_le_mul_of_nonneg_left he h.theta_mem.1.le
  exact mul_nonpos_of_nonneg_of_nonpos (h.velocity_pos x).le (sub_nonpos.mpr
    (slopeF_decreasing.antitoneOn (h.b_half x) (h.a_half x) hba))

theorem J_decreasing (h : Certificate L) : AntitoneOn (J L) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ =>
    (h.J_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (h.J_deriv x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(h.J_deriv x).deriv]
  exact h.Jprime_nonpos (interior_subset hx)

theorem J_bounds (h : Certificate L) (x : ℝ) : 0 < J L x ∧ J L x ≤ J L 0 ∧ J L 0 < 0.17 := by
  refine ⟨h.J_pos x,?_,?_⟩
  · rcases le_total 0 x with hx | hx
    · exact h.J_decreasing self_mem_Ici hx hx
    · rw [← J_even L x]
      exact h.J_decreasing self_mem_Ici (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)
  · rw [h.J_eq, h.g_deriv_zero]
    exact h.seam_min.2

theorem derivative_bounds (h : Certificate L) (x : ℝ) :
    0.84 < deriv (g L) x ∧ deriv (g L) x < 1 := by
  have he (t : ℝ) : deriv (g L) t = exp (-J L t) := (h.g_deriv t).deriv.trans (h.exp_neg_J t).symm
  have hg := h.seam_min.1
  rw [← h.g_deriv_zero, he] at hg
  rw [he,exp_lt_one_iff]
  exact ⟨hg.trans_le (exp_le_exp.mpr (neg_le_neg (h.J_bounds x).2.1)),neg_neg_of_pos (h.J_pos x)⟩

end Certificate
end TetrationEnergy.Single.Fixed
