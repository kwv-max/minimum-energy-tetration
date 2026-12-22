import TetrationEnergy.Single.Contour.ContourLift
import TetrationEnergy.Single.Fixed.FixedCoordinate

/-!
# The two pieces in logarithmic coordinates

On the horizontal ray, Re σ ≤ −5 controls both endpoint distances.
On the central piece the exact value of J₀ is m + iY coth(t/2).
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed
open Complex (I)
open scoped ComplexConjugate
variable {T d L κ x y t : ℝ} {σ z : ℂ} {U : ℂ → ℂ}

theorem coordinate_pole (L : ℝ) (ht : 0 < t) :
    J₀ L (axis t) = poleValue (m L) (Y L) t := by
  have he : Complex.exp (axis t) = -(exp (-t):ℂ) := by
    rw [axis,Complex.exp_add, Complex.exp_pi_mul_I,mul_neg_one,Complex.ofReal_exp,
      Complex.ofReal_neg]
  have hp : 0 < 1-exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have hd : 1+Complex.exp (axis t) ≠ 0 := by
    rw [he,← sub_eq_add_neg]
    exact_mod_cast hp.ne'
  have hs := sinh_pos_iff.mpr (half_pos ht)
  have hc : cosh (t/2)/sinh (t/2) = (1+exp (-t))/(1-exp (-t)) := by
    rw [div_eq_div_iff hs.ne' hp.ne',cosh_eq,sinh_eq]
    have hh : exp (t/2)*exp (-t) = exp (-(t/2)) := by
      rw [← exp_add]; congr 1; ring
    ring_nf at hh ⊢
    linarith only [hh]
  rw [coordinate_eq _ hd, conjP_eq, P_eq,he,poleValue,hc]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_sub]
  rw [← sub_eq_add_neg (1:ℂ)]
  have hp' : (1:ℂ)-(exp (-t):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

private theorem exp_small (hs : σ.re ≤ -5) : ‖Complex.exp σ‖ ≤ 0.01 := by
  have he : (2.718:ℝ)^5 ≤ exp 5 := by
    rw [show (5:ℝ) = (↑(5:ℕ) : ℝ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 5
  rw [Complex.norm_exp]
  apply (exp_le_exp.mpr hs).trans
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  linarith only [he]

theorem coordinate_tail (hY : 0 < Y L) (hs : σ.re ≤ -5) :
    ‖J₀ L σ - P L‖ ≤ 0.021*Y L := by
  have he := exp_small hs
  have hd : 0.99 ≤ ‖1+Complex.exp σ‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-Complex.exp σ)
    rw [norm_one,norm_neg,sub_neg_eq_add] at h
    linarith only [he,h]
  have hp : 0 < ‖1+Complex.exp σ‖ := by linarith only [hd]
  have hn := norm_pos_iff.mp hp
  have hj : J₀ L σ - P L = (-2*I*(Y L:ℂ))*Complex.exp σ / (1+Complex.exp σ) := by
    rw [coordinate_eq _ hn,conjP_eq,P_eq,div_sub' hn]
    congr 1
    ring
  rw [hj,norm_div,div_le_iff₀ hp,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,
    Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hY.le]
  linarith only [mul_le_mul_of_nonneg_left he hY.le,
    mul_le_mul_of_nonneg_left hd hY.le,hY]

theorem PoleParameters.scale_pos {m Y : ℝ} (h : PoleParameters T d m Y)
    (hκ : κ = Y*d/sin T) : 0 < κ :=
  hκ.symm ▸ div_pos (mul_pos h.Y_pos (zero_lt_one.trans_le h.lower))
    (sin_pos_of_pos_of_lt_pi h.angle'.1 h.angle'.2)

private theorem scale_lower {m Y : ℝ} (h : PoleParameters T d m Y)
    (hκ : κ = Y*d/sin T) : (max m (1-m))^2 + 1.084*Y^2 ≤ κ^2 := by
  have hd := zero_lt_one.trans_le h.lower
  have hb : 0.084 + (max m (1-m))^2 / Y^2 ≤ d^2 / sin T^2 - 1 := by
    have hc := h.clear
    unfold clearance at hc
    linarith only [hc,pow_le_pow_left₀ zero_le_one h.lower 2,
      show 0 ≤ 8*0.005/d by positivity]
  have h' := mul_le_mul_of_nonneg_left hb (sq_nonneg Y)
  rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 h.Y_pos.ne'),mul_sub] at h'
  rw [hκ,div_pow,mul_pow]
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

private theorem point_margin (h : PoleParameters T d (m L) (Y L))
    (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T)
    {p : ℝ} (hp : |m L - p| ≤ max (m L) (1-m L)) :
    ‖P L - (p:ℂ)‖ + 0.026*Y L ≤ κ := by
  have hm : max (m L) (1-m L) ≤ Y L := max_le (h.m_range.2.trans hY)
    (by linarith only [h.m_range.1,hY])
  have hs : ‖P L - (p:ℂ)‖^2 ≤ (max (m L) (1-m L))^2 + Y L^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,P_eq]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.I_mul_re,
      Complex.I_mul_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,zero_add,sub_zero]
    have h' := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at h'
    linarith only [h']
  have hy := h.Y_pos
  have hr : ‖P L - (p:ℂ)‖ ≤ 1.5 * Y L := by
    nlinarith only [hs,pow_le_pow_left₀ ((abs_nonneg _).trans hp) hm 2,hy,
      norm_nonneg (P L - (p:ℂ))]
  apply le_of_sq_le_sq _ (h.scale_pos hκ).le
  linarith only [scale_lower h hκ,hs,mul_le_mul_of_nonneg_right hr hy.le,sq_nonneg (Y L)]

theorem ray_margin (h : PoleParameters T d (m L) (Y L))
    (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T) (hs : σ.re ≤ -5)
    (hz : ‖z‖ ≤ 1) (hu : U z = z*J₀ L σ) :
    farthest U z ≤ κ - 0.005*Y L := by
  have hb (p : ℝ) (hp : |m L - p| ≤ max (m L) (1-m L)) :
      ‖z*(J₀ L σ - (p:ℂ))‖ ≤ κ - 0.005*Y L := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hz).trans
    linarith only [norm_sub_le_norm_sub_add_norm_sub (J₀ L σ) (P L) (p:ℂ),
      coordinate_tail h.Y_pos hs,point_margin h hY hκ hp]
  have h₀ := hb 0 (by rw [sub_zero,abs_of_nonneg h.m_range.1]; exact le_max_left _ _)
  have h₁ := hb 1 (by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.m_range.2)]
    exact le_max_right _ _)
  rw [farthest,hu]
  simpa only [Complex.ofReal_zero,Complex.ofReal_one,sub_zero,mul_sub,mul_one] using
    max_le h₀ h₁

end TetrationEnergy.Single.Contour
