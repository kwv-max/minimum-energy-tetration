import TetrationEnergy.QuadraticSector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! 위쪽 주 고정점이 존재한다고 할 때 이차 장벽의 수직 부호가 맞는 정확한 범위. -/
set_option autoImplicit false
namespace TetrationEnergy.Sector
open Real

theorem multiplier_range {L : ℝ} {P : ℂ}
    (hf : expMap L P = P) (hl : 0 < L) (hy : 0 < P.im) (ht : L * P.im < π) :
    0 < ((L:ℂ)*P).re ↔ L < π / 2 := by
  have him := congrArg Complex.im hf
  have hre := congrArg Complex.re hf
  simp only [expMap,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at him hre ⊢
  have ht0 := mul_pos hl hy
  have hπ := Real.pi_pos
  constructor
  · intro hd
    have hθ : L * P.im < π/2 := by
      by_contra! hθ
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith)
      have hx := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (L*P.re)).le hc
      rw [hre] at hx
      exact hd.not_ge (mul_nonpos_of_nonneg_of_nonpos hl.le hx)
    have hsin := Real.mul_le_sin ht0.le hθ.le
    have hx := mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr hd)
      (Real.sin_pos_of_pos_of_lt_pi ht0 ht)
    rw [one_mul,him] at hx
    have hb := hsin.trans_lt hx
    rw [← mul_assoc] at hb
    have hh := lt_of_mul_lt_mul_right (show 2/π * L * P.im < 1 * P.im by simpa using hb) hy.le
    rw [div_mul_eq_mul_div,div_lt_iff₀ hπ] at hh
    linarith
  · intro h
    by_contra! hx
    have he := Real.exp_le_one_iff.mpr hx
    have hm : P.im ≤ 1 := by
      rw [← him]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_le_one _)).trans he
    have hθ := (mul_le_of_le_one_right hl.le hm).trans_lt h
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith,hθ⟩
    have hp := mul_pos (Real.exp_pos (L*P.re)) hc
    rw [hre] at hp
    exact hx.not_gt (mul_pos hl hp)

theorem base_range {a : ℝ} {P : ℂ}
    (hf : expMap (Real.log a) P = P) (ha : 1 < a) (hy : 0 < P.im)
    (ht : Real.log a * P.im < π) :
    0 < ((Real.log a:ℂ)*P).re ↔ a < Real.exp (π / 2) := by
  rw [multiplier_range hf (Real.log_pos ha) hy ht, Real.log_lt_iff_lt_exp (by linarith)]

end TetrationEnergy.Sector
