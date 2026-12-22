import TetrationEnergy.Single.Seams.SignWeldLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The real part of the periodic logarithm

The identity uses a real logarithm. The principal branch of the complex
logarithm disappears after taking the real part. Consequently the same
formula applies at arbitrary heights and on the seam.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real ComplexConjugate
variable {L x y t : ℝ} {u : Cb} {b : Box}

/-- A real logarithm of a squared distance, using cosh − cos. -/
def logDistance (p q : ℝ) : ℝ := Real.log (2*(Real.cosh p - Real.cos q)) / 2

theorem logDistance_pos_arg {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    0 < 2*(Real.cosh p - Real.cos q) :=
  mul_pos zero_lt_two (sub_pos.mpr ((Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr hp)))

theorem K_real {z : ℂ} (hz : 0 < z.re) :
    (K z).re + z.re / 2 = logDistance z.re z.im := by
  have hn : 0 < ‖1 - exp (-z)‖ := norm_pos_iff.mpr (slitPlane_ne_zero (slit_kernel hz))
  have hm : Real.exp (-z.re) * Real.exp z.re = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have he : Real.exp (2*((K z).re + z.re/2)) = 2*(Real.cosh z.re - Real.cos z.im) := by
    rw [show 2*((K z).re+z.re/2) = (K z).re + (K z).re + z.re by ring,
      Real.exp_add,Real.exp_add,K,Complex.log_re,Real.exp_log hn,← sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,one_mul,conj_re,
      Complex.normSq_eq_norm_sq,Complex.norm_exp,exp_re,neg_re,neg_im,Real.cos_neg,Real.cosh_eq]
    linear_combination (Real.exp (-z.re) - 2*Real.cos z.im) * hm
  rw [logDistance,← he,Real.log_exp]
  ring

def partK (u : Cb) (x y t : ℝ) := (K (jump u x y (t-x))).re

theorem partK_eq (hu : mapsBox b u) (hn : t ≠ x) (y : ℝ) :
    partK u x y t + |(path u t).re - (path u x).re|/2 =
      logDistance ((path u t).re - (path u x).re) ((path u t).im - (path u x).im + y) := by
  have hp := (mul_pos b.pos (abs_pos.mpr (sub_ne_zero.mpr hn))).trans_le (jump_re hu x y (t-x))
  have he := K_real hp
  rw [partK]
  simp only [jump,show x+(t-x) = t by ring,flip] at he hp ⊢
  by_cases hr : 0 ≤ t-x
  · simp only [if_pos hr] at he hp ⊢
    simp only [add_re,sub_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,sub_im,mul_I_im,ofReal_re] at he hp
    rwa [abs_of_pos hp]
  · simp only [if_neg hr] at he hp ⊢
    simp only [neg_re,neg_im,add_re,sub_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,
      sub_im,mul_I_im,ofReal_re] at he hp
    rw [abs_of_neg (neg_pos.mp hp)]
    simpa only [logDistance,Real.cosh_neg,Real.cos_neg] using he

/-- Half the logarithm of the ratio in A2. -/
def distanceGap (a b c : ℝ) := logDistance (b+a) c - logDistance (b-a) c

theorem distanceGap_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : b ≠ a) (c : ℝ) :
    0 < distanceGap a b c := by
  have hs : |b-a| < |b+a| := by
    rw [abs_of_pos (add_pos hb ha),abs_lt]
    constructor <;> linarith
  have he := Real.cosh_lt_cosh.mpr hs
  rw [distanceGap,logDistance,logDistance,sub_pos]
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (logDistance_pos_arg (sub_ne_zero.mpr hn) c) (by linarith)) zero_lt_two

def pairedK (u : Cb) (x y t : ℝ) :=
  distanceGap (path u x).re (path u t).re ((path u t).im - (path u x).im + y)

theorem Solves.pair_eq (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hx : 0 ≤ x) (ht : 0 < t) (hn : t ≠ x) (y : ℝ) :
    pairedK u x y t = capped u x t + partK u x y (-t) - partK u x y t := by
  have hp := partK_eq hu.1 hn y
  have hm := partK_eq hu.1 (show -t ≠ x by linarith) y
  have hs := path_re_nonneg hu.1 hx
  have ht' := path_re_pos hu.1 ht
  rw [hu.path_neg h,neg_re,conj_re,neg_im,conj_im,neg_neg,
    show -(path u t).re - (path u x).re = -((path u t).re + (path u x).re) by ring,
    abs_neg,abs_of_pos (add_pos_of_pos_of_nonneg ht' hs),logDistance,Real.cosh_neg] at hm
  rw [pairedK,distanceGap,← hp,logDistance,← hm,capped]
  rcases le_total (path u t).re (path u x).re with hl|hl
  · rw [min_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · rw [min_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl)]
    ring

end TetrationEnergy.Single.Weld
