import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Real interval estimates for the two principal fixed points.
Every decimal in these files denotes a rational number.  The interval
operations below only need positive inputs. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

structure Box (x a b : ℝ) : Prop where
  pos : 0 < a
  lo : a ≤ x
  hi : x ≤ b

namespace Box
variable {x y a b c d : ℝ}

theorem point (h : 0 < x) : Box x x x := ⟨h, le_rfl, le_rfl⟩

theorem positive (h : Box x a b) : 0 < x := h.pos.trans_le h.lo

theorem enclose (h : Box x a b) (hc : 0 < c) (hl : c ≤ a) (hh : b ≤ d) :
    Box x c d := ⟨hc, hl.trans h.lo, h.hi.trans hh⟩

theorem strict (h : Box x a b) (hl : c < a) (hh : b < d) :
    c < x ∧ x < d := ⟨hl.trans_le h.lo, h.hi.trans_lt hh⟩

theorem add (h : Box x a b) (k : Box y c d) : Box (x+y) (a+c) (b+d) :=
  ⟨add_pos h.pos k.pos, add_le_add h.lo k.lo, add_le_add h.hi k.hi⟩

theorem sub (h : Box x a b) (k : Box y c d) (hp : 0 < a-d) : Box (x-y) (a-d) (b-c) :=
  ⟨hp, sub_le_sub h.lo k.hi, sub_le_sub h.hi k.lo⟩

theorem mul (h : Box x a b) (k : Box y c d) : Box (x*y) (a*c) (b*d) :=
  ⟨mul_pos h.pos k.pos, mul_le_mul h.lo k.lo k.pos.le h.positive.le,
    mul_le_mul h.hi k.hi k.positive.le (h.positive.trans_le h.hi).le⟩

theorem div (h : Box x a b) (k : Box y c d) : Box (x/y) (a/d) (b/c) :=
  ⟨div_pos h.pos (k.positive.trans_le k.hi),
    div_le_div₀ h.positive.le h.lo k.positive k.hi,
    div_le_div₀ (h.positive.trans_le h.hi).le h.hi k.pos k.lo⟩

theorem sq (h : Box x a b) : Box (x^2) (a^2) (b^2) := by
  simpa only [pow_two] using h.mul h

theorem one : Box 1 1 1 := point zero_lt_one

theorem two : Box 2 2 2 := point (by norm_num)

theorem pi : Box π 3.1415926535 3.1415926536 :=
  ⟨by norm_num, (show 3.1415926535 ≤ (3.14159265358979323846 : ℝ) by norm_num).trans
    pi_gt_d20.le, pi_lt_d20.le.trans (by norm_num)⟩

theorem logTwo : Box (log 2) 0.6931471803 0.6931471808 :=
  ⟨by norm_num, log_two_gt_d9.le, log_two_lt_d9.le⟩

end Box

private def cPoly (x : ℝ) : ℝ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
    x^12/479001600 - x^14/87178291200

private def sPoly (x : ℝ) : ℝ :=
  x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 +
    x^13/6227020800 - x^15/1307674368000

open Complex (I)

set_option maxHeartbeats 1000000 in
private theorem circle_sum (x : ℝ) :
    (∑ n ∈ Finset.range 16, ((x : ℂ)*I)^n / n.factorial) =
      (cPoly x : ℂ) + (sPoly x : ℂ)*I := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow]
  norm_num [cPoly, sPoly, Nat.factorial, Complex.I_sq, Complex.I_pow_three,
    Complex.I_pow_four, Complex.I_pow_eq_pow_mod 5,
    Complex.I_pow_eq_pow_mod 6,
    Complex.I_pow_eq_pow_mod 7,
    Complex.I_pow_eq_pow_mod 8,
    Complex.I_pow_eq_pow_mod 9,
    Complex.I_pow_eq_pow_mod 10,
    Complex.I_pow_eq_pow_mod 11,
    Complex.I_pow_eq_pow_mod 12,
    Complex.I_pow_eq_pow_mod 13,
    Complex.I_pow_eq_pow_mod 14,
    Complex.I_pow_eq_pow_mod 15]
  ring

private theorem circle_error {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1.34) :
    |cos x - cPoly x| ≤ 0.00000000002 ∧ |sin x - sPoly x| ≤ 0.00000000002 := by
  have hn : ‖(x : ℂ)*I‖ = x := by simp [abs_of_nonneg h]
  have he := Complex.exp_bound' (x := (x : ℂ)*I) (n := 16)
    (by rw [hn]; norm_num; linarith)
  rw [hn, circle_sum] at he
  have hmax : x^16 / (Nat.factorial 16 : ℝ)*2 ≤ 0.00000000002 := by
    calc
      _ ≤ (1.34:ℝ)^16 / (Nat.factorial 16 : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  constructor
  · simpa using (Complex.abs_re_le_norm _).trans (he.trans hmax)
  · simpa using (Complex.abs_im_le_norm _).trans (he.trans hmax)

def ePoly (x : ℝ) : ℝ :=
  1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 +
    x^8/40320 + x^9/362880 + x^10/3628800 + x^11/39916800

private theorem exp_error {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 0.6) :
    |exp x - ePoly x| ≤ 0.00000000001 := by
  have he := Real.exp_bound (x := x) (n := 12) (by rw [abs_of_nonneg h]; linarith) (by decide)
  rw [abs_of_nonneg h] at he
  have hsum : (∑ n ∈ Finset.range 12, x^n / n.factorial) = ePoly x := by
    norm_num [Finset.sum_range_succ, Nat.factorial, ePoly]
  rw [hsum] at he
  refine he.trans ?_
  calc
    _ ≤ (0.6:ℝ)^12 * ((Nat.succ 12 : ℝ) / (Nat.factorial 12 * (12 : ℕ) : ℝ)) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

theorem exp_lower {x a : ℝ} (h : 0 ≤ x) (h' : x ≤ 0.6)
    (ha : a ≤ ePoly x - 0.00000000001) : a ≤ exp x :=
  ha.trans (sub_le_comm.mp (abs_sub_le_iff.mp (exp_error h h')).2)

theorem exp_upper {x b : ℝ} (h : 0 ≤ x) (h' : x ≤ 0.6)
    (hb : ePoly x + 0.00000000001 ≤ b) : exp x ≤ b :=
  (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (exp_error h h')).1).trans hb

/-- Signed residual for the imaginary part, after solving the real part. -/
def residual (L t : ℝ) : ℝ := L * exp (t * cos t / sin t) * sin t - t

structure End (x sl sh cl ch : ℝ) : Prop where
  pos : 0 < x
  top : x ≤ 1.34
  sine : Box (sin x) sl sh
  cosine : Box (cos x) cl ch

private theorem end_poly {x sl sh cl ch : ℝ} (h : 0 < x) (h' : x ≤ 1.34)
    (hs : 0 < sl) (hc : 0 < cl)
    (hl : sl ≤ sPoly x - 0.00000000002) (hh : sPoly x + 0.00000000002 ≤ sh)
    (kl : cl ≤ cPoly x - 0.00000000002) (kh : cPoly x + 0.00000000002 ≤ ch) :
    End x sl sh cl ch := by
  obtain ⟨hcos, hsin⟩ := circle_error h.le h'
  exact ⟨h,h',
    ⟨hs,hl.trans (sub_le_comm.mp (abs_sub_le_iff.mp hsin).2),
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hsin).1).trans hh⟩,
    ⟨hc,kl.trans (sub_le_comm.mp (abs_sub_le_iff.mp hcos).2),
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hcos).1).trans kh⟩⟩

namespace End

variable {x sl sh cl ch L a b : ℝ}

theorem left (hx : End x sl sh cl ch) (hL : Box L a b) (q e : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 0.6) (he : 0 < e) (hql : q ≤ x*cl/sh)
    (hel : e ≤ ePoly q - 0.00000000001) (hl : x < a*e*sl) : 0 < residual L x := by
  have hxe := (exp_lower hq hq' hel).trans
    (exp_le_exp.mpr (hql.trans (((Box.point hx.pos).mul hx.cosine).div hx.sine).lo))
  exact sub_pos.mpr (hl.trans_le (mul_le_mul
    (mul_le_mul hL.lo hxe he.le hL.positive.le) hx.sine.lo hx.sine.pos.le
      (mul_pos hL.positive (exp_pos _)).le))

theorem right (hx : End x sl sh cl ch) (hL : Box L a b) (q e : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 0.6) (hqh : x*ch/sl ≤ q)
    (heh : ePoly q + 0.00000000001 ≤ e) (hh : b*e*sh < x) : residual L x < 0 := by
  have hxe := (exp_le_exp.mpr ((((Box.point hx.pos).mul hx.cosine).div hx.sine).hi.trans
    hqh)).trans (exp_upper hq hq' heh)
  have hp := hL.positive.trans_le hL.hi
  exact sub_neg.mpr ((mul_le_mul (mul_le_mul hL.hi hxe (exp_pos _).le hp.le)
    hx.sine.hi hx.sine.positive.le (mul_pos hp ((exp_pos _).trans_le hxe)).le).trans_lt hh)

end End

theorem two_left : End 1.086461156 0.88498470247 0.88498470254 0.46562009868 0.46562009875 := by
  apply end_poly <;> norm_num [cPoly, sPoly]

theorem two_right : End 1.086461159 0.88498470387 0.88498470394 0.46562009603 0.46562009610 := by
  apply end_poly <;> norm_num [cPoly, sPoly]

theorem e_left : End 1.337235700 0.97284848171 0.97284848178 0.23144293367 0.23144293374 := by
  apply end_poly <;> norm_num [cPoly, sPoly]

theorem e_right : End 1.337235703 0.97284848241 0.97284848248 0.23144293076 0.23144293083 := by
  apply end_poly <;> norm_num [cPoly, sPoly]

theorem two_signs :
    0 < residual (log 2) 1.086461156 ∧ residual (log 2) 1.086461159 < 0 := by
  constructor
  · apply two_left.left Box.logTwo 0.5716236102 1.77114035975 <;> norm_num [ePoly]
  · apply two_right.right Box.logTwo 0.57162360782 1.77114035561 <;> norm_num [ePoly]

theorem e_signs : 0 < residual 1 1.337235700 ∧ residual 1 1.337235703 < 0 := by
  constructor
  · apply e_left.left Box.one 0.31813150679 1.37455701289 <;> norm_num [ePoly]
  · apply e_right.right Box.one 0.31813150346 1.37455700838 <;> norm_num [ePoly]

end TetrationEnergy.Single.Fixed
