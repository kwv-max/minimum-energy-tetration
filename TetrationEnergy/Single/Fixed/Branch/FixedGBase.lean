import TetrationEnergy.Single.Fixed.Branch.FixedGGeometry

/-! An explicit, single-valued complex continuation G of g. The two
logarithms never need to be continued individually beyond the slit plane. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

def X (L : ℝ) (z : ℂ) := (θ L : ℂ)*Pq z
def Yc (L : ℝ) (z : ℂ) := (θ L : ℂ)*Qq z

def G (L : ℝ) (z : ℂ) := z + H (X L z) - H (Yc L z)

theorem G_odd (L : ℝ) (z : ℂ) : G L (-z) = -G L z := by
  rw [G,G,X,Yc,X,Yc,Pq_neg,Qq_neg]
  ring

theorem X_neg (L : ℝ) (z : ℂ) : X L (-z) = Yc L z := by rw [X,Yc,Pq_neg]
theorem Yc_neg (L : ℝ) (z : ℂ) : Yc L (-z) = X L z := by rw [X,Yc,Qq_neg]

theorem XY_sum {z : ℂ} (hc : Chart z) (L : ℝ) : X L z + Yc L z = (θ L : ℂ) := by
  rw [X,Yc,← mul_add,pq_sum hc.ne,mul_one]

namespace Certificate
variable {L : ℝ} {z : ℂ}

theorem theta_norm (h : Certificate L) : ‖(θ L : ℂ)‖ = θ L := by
  rw [Complex.norm_real,Real.norm_of_nonneg h.theta_mem.1.le]

theorem theta_ne (h : Certificate L) : (θ L : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr h.theta_mem.1.ne'

theorem X_ne (h : Certificate L) (hc : Chart z) : X L z ≠ 0 := mul_ne_zero h.theta_ne hc.p_ne
theorem Yc_ne (h : Certificate L) (hc : Chart z) : Yc L z ≠ 0 := mul_ne_zero h.theta_ne hc.q_ne

theorem X_norm (h : Certificate L) (hc : Chart z) : ‖X L z‖ ≤ 2.1 := by
  rw [X,norm_mul,h.theta_norm]
  exact (mul_le_mul h.theta.2.le hc.pnorm (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem Yc_norm (h : Certificate L) (hc : Chart z) : ‖Yc L z‖ ≤ 2.1 := by
  rw [← X_neg]
  exact h.X_norm hc.neg

theorem X_sine (h : Certificate L) (hc : Chart z) : sin (X L z) ≠ 0 :=
  sine_ne (h.X_ne hc) (h.X_norm hc)

theorem Yc_sine (h : Certificate L) (hc : Chart z) : sin (Yc L z) ≠ 0 :=
  sine_ne (h.Yc_ne hc) (h.Yc_norm hc)

theorem G_analytic (h : Certificate L) (hc : Chart z) : AnalyticAt ℂ (G L) z := by
  have hp : AnalyticAt ℂ Pq z :=
    analyticAt_cexp.div (analyticAt_const.add analyticAt_cexp) hc.ne
  have hq : AnalyticAt ℂ Qq z := (analyticAt_const.add analyticAt_cexp).inv hc.ne
  have ha : AnalyticAt ℂ (X L) z := analyticAt_const.mul hp
  have hb : AnalyticAt ℂ (Yc L) z := analyticAt_const.mul hq
  exact (analyticAt_id.add ((H_analytic (h.X_ne hc) (h.X_norm hc)).comp ha)).sub
    ((H_analytic (h.Yc_ne hc) (h.Yc_norm hc)).comp hb)

theorem G_real (h : Certificate L) (t : ℝ) : G L t = (g L t : ℂ) := by
  have hp : Pq t = (p t : ℂ) := by
    rw [Pq,p,ofReal_div,ofReal_add,ofReal_one,ofReal_exp]
  have hq : Qq t = (↑(1-p t) : ℂ) := by
    have hc := strip_chart (z := (t : ℂ)) (by simp;norm_num)
    rw [ofReal_sub,ofReal_one,← hp]
    exact eq_sub_of_add_eq (by rw [add_comm,pq_sum hc.ne])
  have ha : X L t = (a L t : ℂ) := by rw [X,a,hp,ofReal_mul]
  have hb : Yc L t = (b L t : ℂ) := by rw [Yc,b,hq,ofReal_mul]
  rw [G,ha,hb,H_real (h.a_mem t).1 ((h.a_mem t).2.trans h.root.angle.2),
    H_real (h.b_mem t).1 ((h.b_mem t).2.trans h.root.angle.2),
    h.g_formula,ofReal_sub,ofReal_add]

theorem exp_G (h : Certificate L) (hc : Chart z) :
    exp (G L z) = sin (X L z) / sin (Yc L z) := by
  have he : exp z * Yc L z = X L z := by
    unfold X Yc Pq Qq
    rw [div_eq_mul_inv]
    ring
  rw [G,H,H,exp_sub,exp_add,exp_log (slitPlane_ne_zero (sinc_slit (h.X_ne hc) (h.X_norm hc))),
    exp_log (slitPlane_ne_zero (sinc_slit (h.Yc_ne hc) (h.Yc_norm hc))),sinc,sinc]
  field_simp [h.X_ne hc,h.Yc_ne hc,h.Yc_sine hc]
  linear_combination sin (X L z) * he

theorem G_deriv (h : Certificate L) (hc : Chart z) :
    HasDerivAt (G L) (1 + (θ L : ℂ)*Pq z*Qq z *
      (deriv H (X L z) + deriv H (Yc L z))) z := by
  have ha := (H_analytic (h.X_ne hc) (h.X_norm hc)).differentiableAt.hasDerivAt.comp z
    (hc.Pq_deriv.const_mul (θ L : ℂ))
  have hb := (H_analytic (h.Yc_ne hc) (h.Yc_norm hc)).differentiableAt.hasDerivAt.comp z
    (hc.Qq_deriv.const_mul (θ L : ℂ))
  refine (((hasDerivAt_id' z).fun_add ha).fun_sub hb).congr_deriv ?_
  rw [X,Yc]
  ring

theorem G_deriv_even (h : Certificate L) (hc : Chart z) :
    deriv (G L) (-z) = deriv (G L) z := by
  rw [(h.G_deriv hc.neg).deriv,(h.G_deriv hc).deriv,Pq_neg,Qq_neg,X_neg,Yc_neg]
  ring

theorem G_deriv_eq (h : Certificate L) (hc : Chart z) :
    deriv (G L) z = (θ L : ℂ)*Pq z*Qq z * (Real.sin (θ L) : ℂ) /
      (sin (X L z)*sin (Yc L z)) := by
  rw [(h.G_deriv hc).deriv,H_deriv_eq (h.X_ne hc) (h.X_norm hc),
    H_deriv_eq (h.Yc_ne hc) (h.Yc_norm hc)]
  have he : (Real.sin (θ L) : ℂ) = sin (X L z)*cos (Yc L z) + cos (X L z)*sin (Yc L z) := by
    rw [ofReal_sin,← XY_sum hc L,sin_add]
  have hcancel : (θ L : ℂ)*Pq z*Qq z * (1 / X L z + 1 / Yc L z) = 1 := by
    rw [X,Yc]
    field_simp [h.theta_ne,hc.p_ne,hc.q_ne]
    linear_combination pq_sum hc.ne
  rw [he,eq_div_iff (mul_ne_zero (h.X_sine hc) (h.Yc_sine hc))]
  have hd : (1 + (θ L : ℂ)*Pq z*Qq z * ((cos (X L z) / sin (X L z) - 1 / X L z) +
      (cos (Yc L z) / sin (Yc L z) - 1 / Yc L z))) =
      (θ L : ℂ)*Pq z*Qq z * (cos (X L z) / sin (X L z) + cos (Yc L z) / sin (Yc L z)) := by
    linear_combination -hcancel
  rw [hd]
  field_simp [h.X_sine hc,h.Yc_sine hc]
  ring

theorem G_deriv_ne (h : Certificate L) (hc : Chart z) : deriv (G L) z ≠ 0 := by
  rw [h.G_deriv_eq hc]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.theta_ne hc.p_ne) hc.q_ne)
    (ofReal_ne_zero.mpr h.root.sine.ne')) (mul_ne_zero (h.X_sine hc) (h.Yc_sine hc))

end Certificate
end TetrationEnergy.Single.Fixed
