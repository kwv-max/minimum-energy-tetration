import TetrationEnergy.Single.Fixed.Branch.FixedGEnds

/-! Coefficients of the reciprocal derivative expanded in
`U = 1 - tanh(z/2)^2`. Factoring out the common ratio θ/sin θ keeps
all estimates uniform over the entire range in `Certificate`. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

def A (x : ℝ) := x / Real.sin x

def c₀ (x : ℝ) := A x *
  ((1 + x^4/120 + x^8/362880 + x^12/6227020800) - (x^2/6 + x^6/5040 + x^10/39916800))

def c₁ (x : ℝ) := A x * x^2 *
  ((1/12 + x^4/3360 + x^8/15966720) - (x^2/120 + x^6/181440 + x^10/2075673600))

def c₂ (x : ℝ) := A x * x^4 *
  ((1/360 + x^4/181440 + x^8/1245404160) - (x^2/5040 + x^6/11975040))

def c₃ (x : ℝ) := A x * x^6 *
  ((1/20160 + x^4/15966720) - (x^2/362880 + x^6/1245404160))

def c₄ (x : ℝ) := A x * x^8 *
  ((1/1814400 + x^4/2075673600) - (x^2/39916800))

def c₅ (x : ℝ) := A x * x^10 *
  ((1/239500800) - (x^2/6227020800))

def c₆ (x : ℝ) := A x * x^12 *
  ((1/43589145600))

theorem A_bound {L : ℝ} (h : Certificate L) : Box (A (θ L)) 1.205 1.38 := by
  have hp := div_pos h.root.angle.1 h.root.sine
  have he : Real.exp 0.319 ≤ 1.38 :=
    exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])
  rw [A,← Real.exp_log hp,← ℓ]
  exact ⟨by norm_num, by linarith only [h.ell.1,Real.add_one_le_exp (ℓ L)],
    (Real.exp_le_exp.mpr h.ell.2.le).trans he⟩

private theorem xpow {L : ℝ} (h : Certificate L) (n : ℕ) :
    Box (θ L ^ n) (1.08^n) (1.338^n) :=
  ⟨pow_pos (by norm_num) n,pow_le_pow_left₀ (by norm_num) h.theta.1.le n,
    pow_le_pow_left₀ h.root.angle.1.le h.theta.2.le n⟩

theorem c₀_bound {L : ℝ} (h : Certificate L) :
    |c₀ (θ L) - 1| ≤ 0.001 := by
  have hp := h.root.sine
  have hs : 0.75 ≤ Real.sin (θ L) := by
    have hh := (div_le_iff₀ hp).mp (A_bound h).hi
    linarith only [hh,h.theta.1]
  have he := (abs_re_le_norm _).trans (trig9 (z := (θ L : ℂ)) (by
    rw [h.theta_norm]; linarith only [h.theta.2])).2
  rw [h.theta_norm,← ofReal_sin, show sin9 (θ L : ℂ) =
    (↑(θ L - θ L^3/6 + θ L^5/120 - θ L^7/5040 : ℝ) : ℂ) by
      unfold sin9;push_cast;rfl,← ofReal_sub,ofReal_re] at he
  rw [c₀,A,div_mul_eq_mul_div,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₉ := xpow h 9
  have h₁₁ := xpow h 11
  have h₁₃ := xpow h 13
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,h₉.lo,h₉.hi,h₁₁.lo,h₁₁.hi,h₁₃.lo,h₁₃.hi,hs]

theorem c₁_bound {L : ℝ} (h : Certificate L) :
    Box (c₁ (θ L)) 0.096 0.185 := by
  apply (((A_bound h).mul (xpow h 2)).mul
    ((((Box.one.div (Box.point (by norm_num : (0 : ℝ) < 12))).add
      ((xpow h 4).div (Box.point (by norm_num : (0 : ℝ) < 3360)))).add
      ((xpow h 8).div (Box.point (by norm_num : (0 : ℝ) < 15966720)))).sub
      ((((xpow h 2).div (Box.point (by norm_num : (0 : ℝ) < 120))).add
      ((xpow h 6).div (Box.point (by norm_num : (0 : ℝ) < 181440)))).add
      ((xpow h 10).div (Box.point (by norm_num : (0 : ℝ) < 2075673600)))) (by norm_num))).enclose <;> norm_num

theorem c₂_bound {L : ℝ} (h : Certificate L) :
    Box (c₂ (θ L)) 0.00000000001 0.0114 := by
  apply (((A_bound h).mul (xpow h 4)).mul
    ((((Box.one.div (Box.point (by norm_num : (0 : ℝ) < 360))).add
      ((xpow h 4).div (Box.point (by norm_num : (0 : ℝ) < 181440)))).add
      ((xpow h 8).div (Box.point (by norm_num : (0 : ℝ) < 1245404160)))).sub
      (((xpow h 2).div (Box.point (by norm_num : (0 : ℝ) < 5040))).add
      ((xpow h 6).div (Box.point (by norm_num : (0 : ℝ) < 11975040)))) (by norm_num))).enclose <;> norm_num

theorem c₃_bound {L : ℝ} (h : Certificate L) :
    Box (c₃ (θ L)) 0.00000000001 0.00037 := by
  apply (((A_bound h).mul (xpow h 6)).mul
    (((Box.one.div (Box.point (by norm_num : (0 : ℝ) < 20160))).add
      ((xpow h 4).div (Box.point (by norm_num : (0 : ℝ) < 15966720)))).sub
      (((xpow h 2).div (Box.point (by norm_num : (0 : ℝ) < 362880))).add
      ((xpow h 6).div (Box.point (by norm_num : (0 : ℝ) < 1245404160)))) (by norm_num))).enclose <;> norm_num

theorem c₄_bound {L : ℝ} (h : Certificate L) :
    Box (c₄ (θ L)) 0.00000000001 0.0000075 := by
  apply (((A_bound h).mul (xpow h 8)).mul
    (((Box.one.div (Box.point (by norm_num : (0 : ℝ) < 1814400))).add
      ((xpow h 4).div (Box.point (by norm_num : (0 : ℝ) < 2075673600)))).sub
      ((xpow h 2).div (Box.point (by norm_num : (0 : ℝ) < 39916800))) (by norm_num))).enclose <;> norm_num

theorem c₅_bound {L : ℝ} (h : Certificate L) :
    Box (c₅ (θ L)) 0.00000000001 0.000000102 := by
  apply (((A_bound h).mul (xpow h 10)).mul
    ((Box.one.div (Box.point (by norm_num : (0 : ℝ) < 239500800))).sub
      ((xpow h 2).div (Box.point (by norm_num : (0 : ℝ) < 6227020800))) (by norm_num))).enclose <;> norm_num

theorem c₆_bound {L : ℝ} (h : Certificate L) :
    Box (c₆ (θ L)) 0.00000000001 0.0000000011 := by
  apply (((A_bound h).mul (xpow h 12)).mul
    (Box.one.div (Box.point (by norm_num : (0 : ℝ) < 43589145600)))).enclose <;> norm_num

end TetrationEnergy.Single.Fixed.Gluing
