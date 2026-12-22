import Mathlib.Analysis.Real.Pi.Bounds
import TetrationEnergy.AngleRange
import TetrationEnergy.GaussianArc

/-! 띠에서 쓰는 각도 비교함수의 부호 계산. 미분식과 붙임 조건은 별도로 확인한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Vertical

theorem laplace_bound {θ X Q W : ℝ}
    (hd : θ^2 ≤ 5/2) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hq : 63/200 ≤ Q) (hw : -2 ≤ W) :
    -(1-X)/2 - X*Q + 6/25 - 3/25 * θ^2 * X * (1-X) * W < 0 := by
  have hs : 0 ≤ X*(1-X) := mul_nonneg hx (by linarith)
  have h := mul_le_mul_of_nonneg_left (neg_le_neg hw)
    (mul_nonneg (sq_nonneg θ) hs)
  have h' := mul_le_mul_of_nonneg_right hd hs
  have hq' := mul_le_mul_of_nonneg_left hq hx
  linarith [sq_nonneg (240*X-157)]

theorem jump_bound {θ v a b d r j : ℝ}
    (ht : 0 < θ) (hd : θ^2 ≤ 5/2) (ht' : θ ≤ 79/50)
    (hv : 39/50 ≤ v) (hv' : v ≤ 1) (he : 1-v ≤ (47/500)*θ^2)
    (ha : a ≤ 1/v - 1) (hb : 1-v ≤ b)
    (hd' : v ≤ d) (hr : v ≤ r) (hj : j ≤ θ^2 / (12 * (63/100))) :
    (3/2) * ((a-d*b)/θ - (3/25)*θ*(1+d*r)) + j < 0 := by
  have hv0 : 0 < v := by linarith
  have h₀ : a-d*b ≤ (1-v)^2 * (1/v + 1) := by
    have h := mul_le_mul hd' hb (by linarith) (by linarith)
    apply (sub_le_sub ha h).trans
    exact le_of_eq (by field_simp; ring)
  have hi : 1/v + 1 ≤ 23/10 := by
    have h : 1/v ≤ 13/10 := (div_le_iff₀ hv0).mpr (by linarith)
    linarith
  have hh : (1-v)^2 ≤ (47/500)^2*(5/2)*θ^2 := by
    apply (pow_le_pow_left₀ (sub_nonneg.mpr hv') he 2).trans
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg θ)]
  have h1 := h₀.trans (mul_le_mul hh hi (by positivity) (by positivity))
  have h2 := mul_le_mul (hv.trans hd') (hv.trans hr) (by norm_num) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg θ)
  have h4 := mul_le_mul_of_nonneg_left hj ht.le
  have h5 := mul_le_mul_of_nonneg_right ht' (sq_nonneg θ)
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [mul_zero,mul_add,mul_left_comm θ (3/2),mul_sub,mul_div_cancel₀ _ ht.ne']
  norm_num at h4
  nlinarith only [h1,h3,h4,h5,sq_pos_of_pos ht]

theorem angle_to_positive {w : ℂ} (hw : w ≠ 0) {ψ : ℝ}
    (ha : w.re = ‖w‖ * Real.cos ψ) (hl : 0 ≤ ψ) (hu : ψ ≤ 3/2) : 0 < w.re := by
  rw [ha]
  apply mul_pos (norm_pos_iff.mpr hw)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩

end TetrationEnergy.Vertical
