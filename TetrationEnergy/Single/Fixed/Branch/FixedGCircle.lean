import TetrationEnergy.Single.Fixed.Branch.FixedGComparison

/-! Distances on the image of a horizontal line under J₀. The squared
distance is a convex combination of its values at zero and infinity. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing
open scoped ComplexConjugate

namespace Gluing

private theorem circle_algebra (a b k t s : ℝ) :
    k^2*(t^2+2*t*Real.cos s+1) -
      ((a^2+b^2)*(1+t^2)+2*t*((a^2-b^2)*Real.cos s+2*a*b*Real.sin s)) =
      (k^2-(a^2+b^2))*(t-1)^2 +
      4*t*(k^2*Real.cos (s/2)^2-(a*Real.cos (s/2)+b*Real.sin (s/2))^2) := by
  have hc : Real.cos s = 2*Real.cos (s/2)^2-1 := by
    rw [← Real.cos_two_mul,mul_div_cancel₀ _ two_ne_zero]
  have hs : Real.sin s = 2*Real.sin (s/2)*Real.cos (s/2) := by
    rw [← Real.sin_two_mul,mul_div_cancel₀ _ two_ne_zero]
  rw [hc,hs]
  linear_combination 4*t*b^2*(Real.sin_sq_add_cos_sq (s/2))

private theorem circle_num (a b : ℝ) (z : ℂ) :
    ‖((a : ℂ)+I*b) + ((a : ℂ)-I*b)*exp z‖^2 =
      (a^2+b^2)*(1+Real.exp z.re^2) +
      2*Real.exp z.re*((a^2-b^2)*Real.cos z.im+2*a*b*Real.sin z.im) := by
  rw [← normSq_eq_norm_sq,normSq_add,normSq_mul,
    normSq_eq_norm_sq (exp z),norm_exp,normSq_apply,normSq_apply]
  simp only [add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,
    conj_re,conj_im,exp_re,exp_im]
  ring

theorem circle_bound {z : ℂ} {a b k : ℝ} (hz : |z.im| < Real.pi) (hk : 0 < k)
    (he : a^2+b^2 < k^2) (hc : |a+b*Real.tan (z.im/2)| < k) :
    ‖((a : ℂ)+I*b) + ((a : ℂ)-I*b)*exp z‖ < k*‖1+exp z‖ := by
  have hp : 0 < Real.cos (z.im/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [(abs_lt.mp hz).1],by linarith only [(abs_lt.mp hz).2]⟩
  have hs : (a*Real.cos (z.im/2) + b*Real.sin (z.im/2))^2 < k^2*Real.cos (z.im/2)^2 := by
    have ht := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc (abs_nonneg _) (by decide : 2 ≠ 0)) (sq_pos_of_pos hp)
    rw [sq_abs,← mul_pow,Real.tan_eq_sin_div_cos,add_mul,mul_assoc,
      div_mul_cancel₀ _ hp.ne'] at ht
    exact ht
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [circle_num,mul_pow,← normSq_eq_norm_sq,← N,N_eq,← sub_pos,circle_algebra]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he.le) (sq_nonneg _))
    (mul_pos (by positivity) (sub_pos.mpr hs))

end Gluing

theorem J₀_circle {L p k : ℝ} {z : ℂ} (hz : |z.im| < Real.pi) (hk : 0 < k)
    (he : (m L-p)^2 + Y L^2 < k^2) (hc : |m L-p+Y L*Real.tan (z.im/2)| < k) :
    ‖J₀ L z - (p : ℂ)‖ < k := by
  have hh := circle_bound hz hk he hc
  have hp : 0 < ‖1+exp z‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hh) hk.le
  have hn := norm_pos_iff.mp hp
  rw [coordinate_eq _ hn,conjP_eq,P_eq,div_sub' hn,norm_div,div_lt_iff₀ hp]
  rw [show (m L : ℂ) + I*Y L + ((m L : ℂ) - I*Y L)*exp z - (1+exp z)*p =
    (↑(m L-p) : ℂ) + I*Y L + ((↑(m L-p) : ℂ)-I*Y L)*exp z by push_cast;ring]
  exact hh

end TetrationEnergy.Single.Fixed
