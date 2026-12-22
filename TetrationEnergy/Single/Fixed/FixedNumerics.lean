import TetrationEnergy.Single.Fixed.FixedPrincipal

/-! Validated real bounds for the complex multiplier, the welding symbol
and the two radial exponents.  The numerical estimates retain extra digits
until the final division in the exponent. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real

theorem Box.logBound {x a b c d : ℝ} (h : Box x a b)
    (hc : 0 < c) (hc' : c ≤ 0.6) (hd : 0 ≤ d) (hd' : d ≤ 0.6)
    (hl : ePoly c + 0.00000000001 ≤ a) (hu : b ≤ ePoly d - 0.00000000001) :
    Box (log x) c d :=
  ⟨hc, (le_log_iff_exp_le h.positive).mpr ((exp_upper hc.le hc' hl).trans h.lo),
    (log_le_iff_le_exp h.positive).mpr (h.hi.trans (exp_lower hd hd' hu))⟩

theorem two_ell : Box (ℓ (log 2)) 0.2051106862 0.2051106910 := by
  apply (two_bracket.theta.div two_bracket.sine).logBound <;> norm_num [ePoly]

theorem e_ell : Box (ℓ 1) 0.3181315036 0.3181315069 := by
  apply (e_bracket.theta.div e_bracket.sine).logBound <;> norm_num [ePoly]

theorem two_Y : Box (Y (log 2)) 1.56743212 1.56743213 := by
  apply (two_bracket.theta.div Box.logTwo).enclose <;> norm_num

theorem e_Y : Box (Y 1) 1.337235700 1.337235703 := by
  simpa [Y] using e_bracket.theta

theorem two_m : Box (m (log 2)) 0.82467854 0.82467856 := by
  apply ((two_Y.mul two_bracket.cosine).div two_bracket.sine).enclose <;> norm_num

theorem e_m : Box (m 1) 0.31813150 0.31813151 := by
  apply ((e_Y.mul e_bracket.cosine).div e_bracket.sine).enclose <;> norm_num

theorem beta_re (L : ℝ) : (β L).re = 1 - θ L / (2*π) := by
  simp [β, Λ, Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  field_simp

theorem beta_im (L : ℝ) : (β L).im = ℓ L / (2*π) := by
  simp [β, Λ, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  field_simp

theorem beta_formula (L : ℝ) : β L = ((D L : ℂ) + (ℓ L : ℂ)*Complex.I) / (2*π : ℂ) := by
  apply Complex.ext
  · rw [beta_re]
    simp [Complex.div_re, Complex.mul_re, Complex.normSq_apply, D]
    field_simp
  · rw [beta_im]
    simp [Complex.div_im, Complex.mul_im, Complex.normSq_apply]
    field_simp

theorem u_eq (L : ℝ) :
    u L = (ℓ L*(β L).re + θ L*(β L).im) / Complex.normSq (β L) := by
  simp only [u, Λ, Complex.div_re, add_div]

theorem delta_eq (L : ℝ) :
    δ L = (θ L*(β L).re - ℓ L*(β L).im) / Complex.normSq (β L) := by
  simp only [δ, Λ, Complex.div_im, sub_div]

theorem nu_eq (L : ℝ) : ν L = 2*π*θ L / (ℓ L^2 + θ L^2) := by
  simp only [ν, Λ, Complex.normSq_apply, pow_two]

private theorem box_norm {z : ℂ} {a b c d : ℝ} (hr : Box z.re a b) (hi : Box z.im c d) :
    Box (Complex.normSq z) (a^2+c^2) (b^2+d^2) := by
  simpa only [Complex.normSq_apply, pow_two] using hr.sq.add hi.sq

theorem two_beta_re : Box (β (log 2)).re 0.82708433 0.82708434 := by
  rw [beta_re]
  apply (Box.one.sub (two_bracket.theta.div (Box.two.mul Box.pi)) (by norm_num)).enclose <;>
    norm_num

theorem two_beta_im : Box (β (log 2)).im 0.03264437 0.03264439 := by
  rw [beta_im]
  apply (two_ell.div (Box.two.mul Box.pi)).enclose <;> norm_num

theorem e_beta_re : Box (β 1).re 0.78717232 0.78717233 := by
  rw [beta_re]
  apply (Box.one.sub (e_bracket.theta.div (Box.two.mul Box.pi)) (by norm_num)).enclose <;>
    norm_num

theorem e_beta_im : Box (β 1).im 0.05063220 0.05063221 := by
  rw [beta_im]
  apply (e_ell.div (Box.two.mul Box.pi)).enclose <;> norm_num

theorem two_norm : Box (Complex.normSq (β (log 2))) 0.6851341 0.6851342 := by
  apply (box_norm two_beta_re two_beta_im).enclose <;> norm_num

theorem e_norm : Box (Complex.normSq (β 1)) 0.6222038 0.6222040 := by
  apply (box_norm e_beta_re e_beta_im).enclose <;> norm_num

theorem two_u : Box (u (log 2)) 0.29937 0.29938 := by
  rw [u_eq]
  apply (((two_ell.mul two_beta_re).add (two_bracket.theta.mul two_beta_im)).div
    two_norm).enclose <;> norm_num

theorem e_u : Box (u 1) 0.51129 0.51130 := by
  rw [u_eq]
  apply (((e_ell.mul e_beta_re).add (e_bracket.theta.mul e_beta_im)).div e_norm).enclose <;>
    norm_num

theorem two_delta : Box (δ (log 2)) 1.30178 1.30179 := by
  rw [delta_eq]
  apply (((two_bracket.theta.mul two_beta_re).sub (two_ell.mul two_beta_im)
    (by norm_num)).div two_norm).enclose <;> norm_num

theorem e_delta : Box (δ 1) 1.66589 1.66590 := by
  rw [delta_eq]
  apply (((e_bracket.theta.mul e_beta_re).sub (e_ell.mul e_beta_im)
    (by norm_num)).div e_norm).enclose <;> norm_num

theorem two_nu : Box (ν (log 2)) 5.58414240 5.58414247 := by
  rw [nu_eq]
  apply (((Box.two.mul Box.pi).mul two_bracket.theta).div
    (two_ell.sq.add two_bracket.theta.sq)).enclose <;> norm_num

theorem e_nu : Box (ν 1) 4.44695070 4.44695074 := by
  rw [nu_eq]
  apply (((Box.two.mul Box.pi).mul e_bracket.theta).div
    (e_ell.sq.add e_bracket.theta.sq)).enclose <;> norm_num

theorem two_exponent : |2 * (ν (log 2) - 1) - 9.16828| < 0.000005 := by
  rw [abs_lt]
  constructor <;> linarith only [two_nu.lo, two_nu.hi]

theorem e_exponent : |2 * (ν 1 - 1) - 6.89390| < 0.000005 := by
  rw [abs_lt]
  constructor <;> linarith only [e_nu.lo, e_nu.hi]

end TetrationEnergy.Single.Fixed
