import TetrationEnergy.Single.Certificates.CertMoments

/-! A bound through the removable singularity in the derivative of the
curvature. The cancellation in sin³ x − x³ cos x is used before division. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set

private theorem sin_upper {x : ℝ} (hl : 0 < x) (hh : x ≤ 1.34) :
    sin x - x + x^3/6 ≤ x^5/60 := by
  have hn : ‖(x : ℂ)*I‖ = x := by simp [abs_of_pos hl]
  have he := Complex.exp_bound' (x := (x : ℂ)*I) (n := 5)
    (by rw [hn]; norm_num; linarith)
  have hs : (∑ n ∈ Finset.range 5, ((x : ℂ)*I)^n / n.factorial) =
      Complex.ofReal (1-x^2/2+x^4/24) + Complex.ofReal (x-x^3/6)*I := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,mul_pow]
    norm_num [Nat.factorial,Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
    ring
  rw [hn,hs] at he
  have hi := (Complex.abs_im_le_norm _).trans he
  have hm (u v : ℝ) : (Complex.exp ((x:ℂ)*I) - ((u:ℂ)+(v:ℂ)*I)).im = sin x-v := by simp
  rw [hm] at hi
  norm_num [Nat.factorial] at hi
  linarith only [(abs_le.mp hi).2]

private theorem sin_cube_upper {x : ℝ} (hl : 0 < x) (hh : x ≤ 1.34) :
    sin x ^ 3 - x^3*cos x ≤ 0.14*x^7 := by
  have ha := mul_le_mul_of_nonneg_left (sin_upper hl hh) (sq_nonneg x)
  have hb := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := x))
    (pow_pos hl 3).le
  have hc := pow_le_pow_left₀ (sub_nonneg.mpr (sin_le hl.le))
    (show x-sin x ≤ x^3/6 by linarith only [sin_ge_sub_cube hl.le]) 2
  have hd := mul_le_mul_of_nonneg_left (sin_le hl.le) (sq_nonneg (x-sin x))
  have he := mul_le_mul_of_nonneg_left hc hl.le
  linarith only [ha,hb,hd,he,pow_pos hl 7]

theorem curvature_rate {L x : ℝ} (h : Certificate L) (hx : x ∈ Ioo 0 (θ L)) :
    |deriv curvature x| ≤ 2 := by
  have hh : x ≤ 1.34 := hx.2.le.trans (h.theta.2.le.trans (by norm_num))
  have hs : 0.70*x ≤ sin x := by
    have he := (sinc_range hx.1 hh).1
    rwa [sinc_of_ne_zero hx.1.ne',le_div_iff₀ hx.1] at he
  have hu : 0 < sin x := (mul_pos (by norm_num) hx.1).trans_le hs
  have ha : x ∈ Ioo 0 (π/2) := ⟨hx.1,hx.2.trans h.theta_mem.2⟩
  have hp := hx.1
  rw [(curvature_deriv ha).deriv,abs_of_pos (div_pos
    (mul_pos (by norm_num) (sub_pos.mpr (sin_cubed ha))) (by positivity)),
    div_le_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hs 3) (pow_pos hp 3).le
  have hd := mul_le_mul_of_nonneg_right hh (pow_pos hp 6).le
  linarith only [sin_cube_upper hp hh,ht,hd,pow_pos hp 6]

end TetrationEnergy.Single.Fixed.Cert

