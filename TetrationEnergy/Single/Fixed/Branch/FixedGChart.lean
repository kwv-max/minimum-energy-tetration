import TetrationEnergy.Single.Fixed.Branch.FixedGLog

/-! The logistic parameters and the geometric bounds needed for analytic
continuation. The denominator estimates do not depend on a finite grid. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

def Pq (z : ℂ) := exp z / (1+exp z)
def Qq (z : ℂ) := (1+exp z)⁻¹
def W (z : ℂ) := Pq z - Qq z
def U (z : ℂ) := 4*Pq z*Qq z
def N (z : ℂ) := normSq (1+exp z)

structure Chart (z : ℂ) : Prop where
  ne : 1 + exp z ≠ 0
  pnorm : ‖Pq z‖ ≤ 1.56
  qnorm : ‖Qq z‖ ≤ 1.56

variable {z : ℂ}

theorem ne_neg (hn : 1+exp z ≠ 0) : 1+exp (-z) ≠ 0 := by
  rw [exp_neg,← one_div,one_add_div (exp_ne_zero _),add_comm]
  exact div_ne_zero hn (exp_ne_zero _)

theorem Pq_neg (z : ℂ) : Pq (-z) = Qq z := by
  rw [Pq,Qq,exp_neg,← one_div,one_add_div (exp_ne_zero _),div_div_div_cancel_right₀
    (exp_ne_zero _),add_comm,one_div]

theorem Qq_neg (z : ℂ) : Qq (-z) = Pq z := by
  rw [← Pq_neg,neg_neg]

theorem pq_sum (hn : 1 + exp z ≠ 0) : Pq z + Qq z = 1 := by
  rw [Pq,Qq,← one_div,← add_div,add_comm,div_self hn]

theorem W_sq (hn : 1 + exp z ≠ 0) : (W z)^2 = 1 - U z := by
  rw [W,U]
  have hh := congrArg (fun x : ℂ => x^2) (pq_sum hn)
  linear_combination hh

theorem Chart.neg (h : Chart z) : Chart (-z) := by
  exact ⟨ne_neg h.ne,by rw [Pq_neg]; exact h.qnorm,by rw [Qq_neg]; exact h.pnorm⟩

theorem Chart.p_ne (h : Chart z) : Pq z ≠ 0 := div_ne_zero (exp_ne_zero _) h.ne

theorem Chart.q_ne (h : Chart z) : Qq z ≠ 0 := inv_ne_zero h.ne

theorem Chart.U_ne (h : Chart z) : U z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) h.p_ne) h.q_ne

theorem Chart.N_pos (h : Chart z) : 0 < N z := normSq_pos.mpr h.ne

theorem Chart.Pq_deriv (h : Chart z) : HasDerivAt Pq (Pq z*Qq z) z := by
  refine ((Complex.hasDerivAt_exp z).fun_div ((Complex.hasDerivAt_exp z).const_add 1)
    h.ne).congr_deriv ?_
  unfold Pq Qq
  field_simp [h.ne]
  ring

theorem Chart.Qq_deriv (h : Chart z) : HasDerivAt Qq (-(Pq z*Qq z)) z := by
  refine (((Complex.hasDerivAt_exp z).const_add 1).inv h.ne).congr_deriv ?_
  unfold Pq Qq
  field_simp [h.ne]

theorem N_eq (z : ℂ) :
    N z = (Real.exp z.re)^2 + 2 * Real.exp z.re * Real.cos z.im + 1 := by
  rw [N,normSq_add,normSq_one,normSq_eq_norm_sq,norm_exp,one_mul,conj_re,exp_re]
  ring

theorem cosine_lower {s : ℝ} (hs : |s| ≤ 2.43) : -0.765 ≤ Real.cos s := by
  have hu : Real.cos 0.71 ≤ 0.765 := by
    have he := (abs_sub_le_iff.mp (Real.cos_bound (x := 0.71) (by norm_num))).1
    norm_num at he
    linarith only [he]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (x := 0.71) (y := Real.pi-|s|)
    (by norm_num) (sub_le_self _ (abs_nonneg _)) (by linarith only [hs,Real.pi_gt_d2])
  rw [Real.cos_pi_sub,Real.cos_abs] at hh
  linarith only [hu,hh]

theorem N_lower (hs : |z.im| ≤ 2.43) : 0.414 ≤ N z := by
  rw [N_eq]
  linarith only [sq_nonneg (Real.exp z.re - 0.765),
    mul_le_mul_of_nonneg_left (cosine_lower hs) (Real.exp_pos z.re).le]

theorem Qq_norm (hs : |z.im| ≤ 2.43) : ‖Qq z‖ ≤ 1.56 := by
  have hh : 0 < N z := lt_of_lt_of_le (by norm_num) (N_lower hs)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
  rw [Qq,norm_inv,inv_pow,Complex.sq_norm,← one_div]
  change 1 / N z ≤ 1.56^2
  rw [div_le_iff₀ hh]
  linarith only [N_lower hs]

theorem strip_chart (hs : |z.im| ≤ 2.43) : Chart z := by
  refine ⟨normSq_pos.mp (lt_of_lt_of_le (by norm_num) (N_lower hs)),?_,Qq_norm hs⟩
  rw [← Qq_neg]
  apply Qq_norm
  simpa

theorem Qq_re (z : ℂ) : (Qq z).re = (1 + Real.exp z.re*Real.cos z.im)/N z := by
  rw [Qq,inv_re,add_re,one_re,exp_re,N]

theorem Qq_im (z : ℂ) : (Qq z).im = -(Real.exp z.re*Real.sin z.im)/N z := by
  rw [Qq,inv_im,add_im,one_im,zero_add,exp_im,N]

theorem Pq_im (h : Chart z) : (Pq z).im = Real.exp z.re*Real.sin z.im/N z := by
  have hi := congrArg Complex.im (pq_sum h.ne)
  rw [add_im,Qq_im,one_im,neg_div] at hi
  exact sub_eq_zero.mp hi

theorem Qq_real (hs : |z.im| ≤ 2.43) : |(Qq z).re| ≤ 1.28 := by
  have h := strip_chart hs
  have hp := h.N_pos
  have hh := mul_le_mul_of_nonneg_left (cosine_lower hs) (Real.exp_pos z.re).le
  rw [Qq_re,abs_le,le_div_iff₀ hp,div_le_iff₀ hp,N_eq]
  constructor
  · linarith only [sq_nonneg (Real.exp z.re - 1.064),hh,Real.exp_pos z.re]
  · linarith only [sq_nonneg (Real.exp z.re - 0.4662),hh,Real.exp_pos z.re]

theorem Pq_real (hs : |z.im| ≤ 2.43) : |(Pq z).re| ≤ 1.28 := by
  rw [← Qq_neg]
  apply Qq_real
  simpa

end TetrationEnergy.Single.Fixed.Gluing
