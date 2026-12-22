import TetrationEnergy.Single.Fixed.Branch.FixedGChart

/-! The variable U = 1 − tanh²(z/2) retains the correlation between angle
and radius. It places the reciprocal derivative in a disk that stays away
from the imaginary axis even on the wider strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex
variable {z : ℂ}

theorem U_norm (z : ℂ) : ‖U z‖ = 4*Real.exp z.re / N z := by
  rw [U,Pq,Qq,norm_mul,norm_mul,norm_div,norm_exp,norm_inv,Complex.norm_ofNat,
    N,normSq_eq_norm_sq]
  ring

theorem U_real (h : Chart z) : (U z).re =
    Real.cos z.im*‖U z‖ + (1-Real.cos z.im^2)/2*‖U z‖^2 := by
  have he : U z = 4 * (Qq z - Qq z^2) := by
    rw [U, show Pq z = 1 - Qq z from eq_sub_of_add_eq (pq_sum h.ne)]
    ring
  rw [U_norm,he,mul_re, show (4:ℂ).re = 4 by norm_num, show (4:ℂ).im = 0 by norm_num,
    zero_mul,sub_zero,sub_re,pow_two (Qq z),mul_re,Qq_re,Qq_im]
  field_simp [h.N_pos.ne']
  rw [N_eq]
  linear_combination 2*(Real.exp z.re)^2 * Real.sin_sq_add_cos_sq z.im

theorem W_norm (h : Chart z) : ‖W z‖^2 = 1 - Real.cos z.im*‖U z‖ := by
  have he : W z = (exp z - 1)/(1+exp z) := by
    rw [W,Pq,Qq,← one_div,sub_div]
  rw [he,Complex.sq_norm,normSq_div,normSq_sub,normSq_one,map_one,mul_one,
    normSq_eq_norm_sq,norm_exp,exp_re,U_norm]
  change (_ + _ - _) / N z = _
  field_simp [h.N_pos.ne']
  rw [N_eq]
  ring

theorem U_le {k : ℝ} (h : Chart z) (hc : k ≤ Real.cos z.im) (hk : -1 < k) :
    ‖U z‖ ≤ 2/(1+k) := by
  rw [U_norm,div_le_div_iff₀ h.N_pos (by linarith),N_eq]
  linarith only [mul_le_mul_of_nonneg_left hc (Real.exp_pos z.re).le,
    sq_nonneg (Real.exp z.re - 1)]

theorem U_wide (hs : |z.im| ≤ 2.43) : ‖U z‖ ≤ 8.6 :=
  (U_le (strip_chart hs) (cosine_lower hs) (by norm_num)).trans (by norm_num)

theorem U_narrow {L : ℝ} (h : Certificate L) (hs : |z.im| ≤ θ L) : ‖U z‖ ≤ 1.64 := by
  have hp : (0.22:ℝ) ≤ Real.sin 0.23 := by
    linarith only [Real.sin_ge_sub_cube (show (0:ℝ) ≤ 0.23 by norm_num)]
  have hc : 0.22 ≤ Real.cos z.im := by
    rw [← Real.cos_abs,← Real.sin_pi_div_two_sub]
    exact hp.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (sub_le_self _ (abs_nonneg _)) (by linarith only [hs,h.theta.2,Real.pi_gt_d2]))
  exact (U_le (strip_chart (hs.trans (by linarith [h.theta.2]))) hc (by norm_num)).trans
    (by norm_num)

theorem U_parabola (hs : |z.im| ≤ 2.43) :
    0.2*‖U z‖^2 - 0.77*‖U z‖ ≤ (U z).re := by
  have h := strip_chart hs
  have hc := cosine_lower hs
  rw [U_real h]
  rcases le_total 0 (Real.cos z.im) with hp|hn
  · have ha : ‖U z‖ ≤ 2 := by simpa using U_le h hp (by norm_num)
    have hb : 0 ≤ (1 - Real.cos z.im^2)/2 * ‖U z‖^2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_sq_le_one _)) (by norm_num)) (sq_nonneg _)
    linarith only [hb,mul_nonneg hp (norm_nonneg (U z)),
      mul_le_mul_of_nonneg_right ha (norm_nonneg (U z)),norm_nonneg (U z)]
  · have hh : 0.2 ≤ (1 - Real.cos z.im^2)/2 := by
      nlinarith only [hc,hn]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖U z‖),
      mul_le_mul_of_nonneg_right hc (norm_nonneg (U z)),norm_nonneg (U z)]

theorem W_wide (hs : |z.im| ≤ 2.43) : ‖W z‖ ≤ 2.76 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
  rw [W_norm (strip_chart hs)]
  linarith only [U_wide hs,mul_le_mul_of_nonneg_right (cosine_lower hs) (norm_nonneg (U z))]

theorem exp_three : (20:ℝ) < Real.exp 3 ∧ Real.exp 3 < 21 := by
  have he : Real.exp 3 = Real.exp 1^3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact ⟨lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num)
    Real.exp_one_gt_d9.le 3), (pow_le_pow_left₀ (Real.exp_pos _).le
      Real.exp_one_lt_d9.le 3).trans_lt (by norm_num)⟩

theorem U_compact (h : Chart z) (ht : |z.re| ≤ 3) : 0.09 ≤ ‖U z‖ := by
  have hp := Real.exp_pos z.re
  have hh := (Real.exp_le_exp.mpr (abs_le.mp ht).2).trans exp_three.2.le
  have hl := (Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp ht).1)).trans exp_three.2.le
  rw [Real.exp_neg, ← one_div,div_le_iff₀ hp] at hl
  rw [U_norm,le_div_iff₀ h.N_pos,N_eq]
  linarith only [hl,hp,mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_right (Real.cos_le_one z.im) hp.le]

end TetrationEnergy.Single.Fixed.Gluing
