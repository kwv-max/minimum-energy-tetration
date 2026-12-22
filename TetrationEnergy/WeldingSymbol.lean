import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The lower bound for the real Fourier multiplier in docs/Welding.md. -/

set_option autoImplicit false
namespace TetrationEnergy.Welding

open Real

def mass (b q : ℝ) : ℝ := (1 + b) * (1 + q^2)

def energy (b q c : ℝ) : ℝ := 1 + b * q^2 - (1 + b) * q * c

theorem energy_identity (b q c : ℝ) :
    2 * energy b q c =
    (1 - b) * (1 - q^2) + (1 + b) * ((1 - q)^2 + 2*q*(1 - c)) := by
  unfold energy
  ring

private theorem outside {b q c : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hc : c ≤ 1)
    (hs : 0 ≤ (1 - b) * (1 - q^2)) (hd : 1 + q^2 ≤ 25*(1 - q)^2) :
    mass b q ≤ 50 * energy b q c := by
  have hp : 0 ≤ 1+b := by linarith
  have he := mul_nonneg hp (mul_nonneg (show 0 ≤ 2*q by positivity) (sub_nonneg.mpr hc))
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left hd hp, he, hs, energy_identity b q c]

theorem small_q {b q c : ℝ} (hb : 0 ≤ b) (hB : b ≤ 1)
    (hq : 0 ≤ q) (hQ : q ≤ 3/4) (hc : c ≤ 1) :
    mass b q ≤ 50 * energy b q c := by
  apply outside hb hq hc
  · exact mul_nonneg (sub_nonneg.mpr hB) (by nlinarith)
  · nlinarith only [mul_nonneg (show 0 ≤ 3/4 - q by linarith)
      (show 0 ≤ 4/3 - q by linarith)]

theorem large_q {b q c : ℝ} (hb : 1 ≤ b) (hq : 2 ≤ q) (hc : c ≤ 1) :
    mass b q ≤ 50 * energy b q c := by
  apply outside (by linarith) (by linarith) hc
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
  · nlinarith only [mul_nonneg (show 0 ≤ q - 3/4 by linarith)
      (show 0 ≤ q - 4/3 by linarith)]

theorem middle_q {b q c : ℝ} (hb : 0 ≤ b) (hq : 1/2 ≤ q) (hQ : q ≤ 2)
    (hc : c ≤ 3/10) : mass b q ≤ 50 * energy b q c := by
  have hq' : 0 ≤ q := by linarith
  have h1 : 1 + q^2 ≤ 5 := by nlinarith
  have h2 : 1/10 ≤ 1 - q*c := by
    linarith only [hQ, mul_le_mul_of_nonneg_left hc hq']
  have h3 : 1/10 ≤ q*(q-c) := by
    nlinarith only [mul_nonneg (show 0 ≤ q-1/2 by linarith)
      (show 0 ≤ q+1/5 by linarith), mul_le_mul_of_nonneg_left hc hq']
  unfold mass energy
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h1 hb,mul_le_mul_of_nonneg_left h3 hb]

private theorem exp_low : 4/3 ≤ exp (0.295 : ℝ) := by
  calc
    _ ≤ (0.295/8 + 1 : ℝ)^8 := by norm_num
    _ ≤ exp (0.295/8)^8 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 8
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem exp_high : 1/2 ≤ exp (-0.52 : ℝ) := by
  calc
    _ ≤ (-0.26 + 1 : ℝ)^2 := by norm_num
    _ ≤ exp (-0.26)^2 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 2
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem fourier_lower {u δ : ℝ} (hu : 0.295 ≤ u) (hU : u ≤ 0.52)
    (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) (s : ℝ) :
    mass (exp (-2*π*s)) (exp (-u-δ*s)) ≤
      50 * energy (exp (-2*π*s)) (exp (-u-δ*s)) (cos (u*s-δ)) := by
  have hδ : 0 < δ := by linarith
  have hpos := Real.pi_pos
  have hb := (exp_pos (-2*π*s)).le
  have hq := (exp_pos (-u-δ*s)).le
  have hc := cos_le_one (u*s-δ)
  by_cases hs : 0 ≤ s
  · apply small_q hb (exp_le_one_iff.mpr (by nlinarith)) hq _ hc
    have h : 4/3 ≤ exp (u+δ*s) :=
      exp_low.trans (exp_le_exp.mpr (by linarith [mul_nonneg hδ.le hs]))
    rw [show -u-δ*s = -(u+δ*s) by ring, Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have hs' : s ≤ 0 := le_of_not_ge hs
  by_cases hbig : 2 ≤ exp (-u-δ*s)
  · exact large_q (one_le_exp_iff.mpr (by nlinarith)) hbig hc
  apply middle_q hb (exp_high.trans (exp_le_exp.mpr
    (by linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hs']))) (le_of_not_ge hbig)
  have he : -u-δ*s < 1 := by linarith [Real.add_one_le_exp (-u-δ*s)]
  have hn : -1.2 ≤ s := by nlinarith
  have hy : 1.28 ≤ δ-u*s := by nlinarith
  have hz : δ-u*s ≤ π := by
    linarith only [pi_gt_three, hD, mul_le_mul_of_nonpos_right hU hs', hn]
  rw [← Real.cos_neg, neg_sub]
  refine (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hz hy).trans ?_
  rw [← Real.sin_pi_div_two_sub]
  exact (Real.sin_le (by linarith [pi_gt_three])).trans (by linarith [pi_lt_d2])

end TetrationEnergy.Welding
