import TetrationEnergy.Single.Contour.ContourHyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform lower bound on the lifted pole segment

With X bounded above by d t + 0.005 t³ and |y| by 0.025 t², the
constant C₁ in §7 is at most 0.016 for every d ≥ 1. We use this single
rational upper bound and retain an explicit positive margin.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real
variable {x y t d T : ℝ}

def upperX (d t : ℝ) : ℝ := d*t + 0.005*t^3
def poleRatio (T x y : ℝ) : ℝ :=
  (cos y - cos T / sin T * sin y) / (sinh (x/2)^2 + sin (y/2)^2)

private theorem upperX_lower (hd : 1 ≤ d) (ht : 0 < t) :
    t/2 ≤ d*t/2 ∧ d*t/2 ≤ sinh (upperX d t / 2) := by
  have hl : t/2 ≤ d*t/2 := by linarith only [mul_le_mul_of_nonneg_right hd ht.le]
  have hm : d*t/2 ≤ upperX d t / 2 := by
    unfold upperX
    linarith only [show 0 ≤ t^3 by positivity]
  exact ⟨hl,hm.trans (self_le_sinh_iff.mpr (((half_pos ht).le.trans hl).trans hm))⟩

private theorem time_sq (ht : t ∈ Ioc 0 5) : t^2 ≤ 25 := by
  nlinarith only [ht.1,ht.2]

private theorem numerator_lower (hT : |cos T / sin T| ≤ 0.30)
    (ht : t ∈ Ioc 0 5) (hy : |y| ≤ 0.025*t^2) :
    1-0.015375*t^2 ≤ cos y - cos T / sin T * sin y := by
  have hs : cos T / sin T * sin y ≤ 0.30 * (0.025*t^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hT (abs_sin_le_abs.trans hy) (abs_nonneg _) (by norm_num)
  have hy' : y^2 ≤ 0.025^2*25*t^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h
    linarith only [h,mul_le_mul_of_nonneg_right (time_sq ht) (sq_nonneg t)]
  linarith only [one_sub_sq_div_two_le_cos (x := y),hs,hy',sq_nonneg t]

private theorem denominator_error (hd : 1 ≤ d) (ht : 0 < t) (hy : |y| ≤ 0.025*t^2) :
    sin (y/2)^2 ≤ 0.000625*t^2*sinh (upperX d t / 2)^2 := by
  have h := upperX_lower hd ht
  have h' : |sin (y/2)| ≤ 0.025*t*sinh (upperX d t / 2) := by
    apply abs_sin_le_abs.trans
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hy,mul_le_mul_of_nonneg_left (h.1.trans h.2) ht.le]
  have h'' := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs] at h''
  linarith only [h'']

theorem poleRatio_lower (hd : 1 ≤ d) (hT : |cos T / sin T| ≤ 0.30)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (upperX d t)) (hy : |y| ≤ 0.025*t^2) :
    (1 - 0.016*t^2)/sinh (upperX d t / 2)^2 ≤ poleRatio T x y := by
  have hs := sinh_pos_iff.mpr (half_pos hx.1)
  have hs' : sinh (x/2) ≤ sinh (upperX d t /2) := sinh_le_sinh.mpr (by linarith only [hx.2])
  have hp := hs.trans_le hs'
  have hc : 0 ≤ 1 - 0.016*t^2 := by linarith only [time_sq ht]
  rw [poleRatio, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (numerator_lower hT ht hy) (sq_nonneg (sinh (upperX d t/2))),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hs' 2) hc,
    denominator_error hd ht.1 hy, sq_nonneg (t*sin (y/2))]

theorem poleRatio_gap (hd : 1 ≤ d) (hT : |cos T / sin T| ≤ 0.30)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (upperX d t)) (hy : |y| ≤ 0.025*t^2) :
    -(d^2-1)/3 - 8*0.005/d - 4*0.016 ≤ d^2*poleRatio T x y - 1/sinh (t/2)^2 := by
  have h := upperX_lower hd ht.1
  have hp := (half_pos ht.1).trans_le (h.1.trans h.2)
  have he : (d^2*t^2)/sinh (upperX d t / 2)^2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ ((half_pos ht.1).le.trans h.1) h.2 2]
  have hc := hyperbolic_gap hd ht.1
  have hr := mul_le_mul_of_nonneg_left (poleRatio_lower hd hT ht hx hy) (sq_nonneg d)
  change -(d^2-1)/3 - 8*0.005/d ≤ d^2/sinh (upperX d t / 2)^2 - 1/sinh (t/2)^2 at hc
  simp only [div_eq_mul_inv] at he hc hr ⊢
  linarith only [he,hc,hr]

/-- A scalar clearance, independent of the parameter t and the polynomial order. -/
def clearance (T d m Y : ℝ) : ℝ :=
  d^2 / sin T^2 - 1 - (max m (1-m))^2/Y^2 - (d^2-1)/3 - 8*0.005/d - 4*0.016

theorem clearance_le {m Y : ℝ} (hd : 1 ≤ d) (hT : |cos T / sin T| ≤ 0.30)
    (ht : t ∈ Ioc 0 5) (hx : x ∈ Ioc 0 (upperX d t)) (hy : |y| ≤ 0.025*t^2) :
    clearance T d m Y ≤ d^2 * (1/sin T^2 + poleRatio T x y) -
      ((max m (1-m))^2/Y^2 + (cosh (t/2)/sinh (t/2))^2) := by
  have hs := sinh_pos_iff.mpr (half_pos ht.1)
  have he : (cosh (t/2)/sinh (t/2))^2 = 1+1/sinh (t/2)^2 := by
    rw [div_pow]
    field_simp
    linarith only [cosh_sq_sub_sinh_sq (t/2)]
  rw [he,clearance]
  have h := poleRatio_gap hd hT ht hx hy
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end TetrationEnergy.Single.Contour
