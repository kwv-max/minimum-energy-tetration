import TetrationEnergy.Single.Fourier.FourierTail
import TetrationEnergy.Single.Montel.MontelCorners
import TetrationEnergy.Single.Estimates.Plane
import Mathlib.Analysis.Complex.Schwarz

/-!
The Möbius chart from the horizontal strip to the unit disk. Its exact
weight ratio gives uniform control on every interior horizontal substrip.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Set Filter Topology Metric Real
open Complex (I)
open scoped ComplexConjugate

/-- Inverse to the logarithmic coordinate in §5, with χ(0) = -1. -/
def chi (T : ℝ) (z : ℂ) : ℂ :=
  (circleMap 0 1 T - Complex.exp z) / (1 - circleMap 0 1 T * Complex.exp z)

/-- A scaled polynomial vector field pulled back to the strip. -/
def scaledPull (T c : ℝ) (P X : ℂ → ℂ) (z : ℂ) : ℂ :=
  (c:ℂ) * pull P X (chi T z)

variable {T : ℝ} {z : ℂ}

theorem open_subset_closed : openStrip ⊆ closedStrip :=
  fun _ h => ⟨h.1.le, h.2.le⟩

private theorem corner_mul (T : ℝ) :
    circleMap 0 1 T * circleMap 0 1 (-T) = 1 := by
  rw [← conj_circleMap_zero, Complex.mul_conj']
  simp

private theorem corner_dist (hT : T ∈ Ioo 0 π) :
    ‖circleMap 0 1 T - circleMap 0 1 (-T)‖ = 2 * sin T := by
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have he : circleMap 0 1 T - circleMap 0 1 (-T) = (↑(2 * sin T) : ℂ) * I := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, circleMap_zero_re,
      circleMap_zero_im, Real.sin_neg, Real.cos_neg, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I,
    mul_one]

theorem chi_den_ne (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip) :
    1 - circleMap 0 1 T * Complex.exp z ≠ 0 := by
  intro he
  have hn : circleMap 0 1 T ≠ 0 := by
    exact norm_ne_zero_iff.mp (by simp)
  have ha : circleMap 0 1 (-T) = Complex.exp z :=
    mul_left_cancel₀ hn ((corner_mul T).trans (sub_eq_zero.mp he))
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have hp : 0 ≤ (Complex.exp z).im :=
    (Complex.exp_im z).symm ▸ mul_nonneg (exp_pos _).le
      (sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)
  rw [← ha, circleMap_zero_im, Real.sin_neg, one_mul] at hp
  exact (neg_lt_zero.mpr hs).not_ge hp

theorem chi_analytic (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip) :
    AnalyticAt ℂ (chi T) z := by
  unfold chi
  exact AnalyticAt.div (by fun_prop) (by fun_prop) (chi_den_ne hT hz)

theorem chi_zero (hT : T ∈ Ioo 0 π) : chi T 0 = -1 := by
  rw [chi, div_eq_iff (chi_den_ne hT (by simp [closedStrip, pi_pos.le]))]
  simp

theorem chi_gap (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip) :
    (1 - ‖chi T z‖^2) * ‖1 - circleMap 0 1 T * Complex.exp z‖^2 =
      4 * sin T * Real.exp z.re * sin z.im := by
  have hn := norm_ne_zero_iff.mpr (chi_den_ne hT hz)
  rw [chi, norm_div, div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hn), one_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul]
  have ha : Complex.normSq (circleMap 0 1 T) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp
  rw [ha, one_mul, one_mul, Complex.conj_re, Complex.mul_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, circleMap_zero_im, Complex.exp_im]
  ring

theorem chi_factor (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip) :
    ‖diskFactor T (chi T z)‖ * ‖1 - circleMap 0 1 T * Complex.exp z‖^2 =
      4 * (sin T)^2 * Real.exp z.re := by
  let a := circleMap 0 1 T
  let b := circleMap 0 1 (-T)
  let q := 1 - a * Complex.exp z
  have he : chi T z * q = a - Complex.exp z := div_mul_cancel₀ _ (chi_den_ne hT hz)
  have hab : a * b = 1 := corner_mul _
  have h1 : (chi T z - a) * q = a * Complex.exp z * (a - b) := by
    rw [sub_mul, he]
    unfold q
    linear_combination Complex.exp z * hab
  have h2 : (chi T z - b) * q = a - b := by
    rw [sub_mul, he]
    unfold q
    linear_combination Complex.exp z * hab
  have h3 : diskFactor T (chi T z) * q^2 =
      (a * Complex.exp z * (a - b)) * (a - b) := by
    rw [← h1, ← h2]
    change ((chi T z - a) * (chi T z - b)) * q^2 = _
    ring
  change _ * ‖q‖^2 = _
  rw [← norm_pow, ← norm_mul, h3, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    show ‖a - b‖ = _ from corner_dist hT, show ‖a‖ = 1 by simp [a]]
  ring

theorem chi_mem_away (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip) :
    chi T z ∈ away T := by
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have ht := sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
  have hn := norm_pos_iff.mpr (chi_den_ne hT hz)
  have hg := chi_gap hT hz
  have hf := chi_factor hT hz
  constructor
  · apply mem_closedBall_zero_iff.mpr
    have hp : 0 ≤ 1 - ‖chi T z‖^2 :=
      nonneg_of_mul_nonneg_left (hg.symm ▸ (by positivity : 0 ≤
        4 * sin T * Real.exp z.re * sin z.im)) (by positivity)
    nlinarith
  · intro hc
    rw [diskFactor_eq_zero.mpr hc, norm_zero, zero_mul] at hf
    exact (show 0 < 4 * (sin T)^2 * Real.exp z.re by positivity).ne hf

theorem chi_mem_disk (hT : T ∈ Ioo 0 π) (hz : z ∈ openStrip) : chi T z ∈ disk := by
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have ht := sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have hg := chi_gap hT (open_subset_closed hz)
  have hp : 0 < 1 - ‖chi T z‖^2 :=
    pos_of_mul_pos_left (hg.symm ▸ (by positivity : 0 <
      4 * sin T * Real.exp z.re * sin z.im)) (sq_nonneg _)
  apply mem_ball_zero_iff.mpr
  nlinarith

theorem chi_ratio (hT : T ∈ Ioo 0 π) (hz : z ∈ openStrip) :
    ‖diskFactor T (chi T z)‖ / (1 - ‖chi T z‖^2) = sin T / sin z.im := by
  have hc := open_subset_closed hz
  have hn := norm_pos_iff.mpr (chi_den_ne hT hc)
  have hw := mem_ball_zero_iff.mp (chi_mem_disk hT hz)
  have hg := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide : 2 ≠ 0))
  rw [div_eq_div_iff hg.ne' (sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne']
  apply mul_right_cancel₀ (pow_ne_zero 2 hn.ne')
  linear_combination sin z.im * (chi_factor hT hc) - sin T * (chi_gap hT hc)

/-- The Hardy estimate is independent of the real part of the strip point. -/
theorem norm_chi_le {f : ℂ → ℂ} (hT : T ∈ Ioo 0 π)
    (hf : DiskGrowth T 1 f) (hz : z ∈ openStrip) :
    ‖f (chi T z)‖ ≤ √(sin T / sin z.im) := by
  simpa only [one_mul, chi_ratio hT hz] using hf.norm_le zero_le_one (chi_mem_disk hT hz)

/-- Reversing the real coordinate conjugates the disk point. -/
theorem chi_reflect (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip) :
    chi T (-conj z) = conj (chi T z) := by
  have hz' : -conj z ∈ closedStrip := by simpa [closedStrip] using hz
  have h1 := chi_den_ne hT hz'
  have h2 : conj (1 - circleMap 0 1 T * Complex.exp z) ≠ 0 :=
    by simpa only [ne_eq, map_eq_zero] using chi_den_ne hT hz
  rw [chi, chi, map_div₀, div_eq_div_iff h1 h2, map_sub, map_sub, map_one, map_mul,
    Complex.exp_neg, ← Complex.exp_conj, conj_circleMap_zero]
  have h := corner_mul T
  let v := Complex.exp (conj z)
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hv
  change (circleMap 0 1 T - v⁻¹) * (1 - circleMap 0 1 (-T) * v) * v =
    (circleMap 0 1 (-T) - v) * (1 - circleMap 0 1 T * v⁻¹) * v
  field_simp
  linear_combination (1 - v^2) * h

theorem chi_boundary (hT : T ∈ Ioo 0 π) {y : ℝ} (hy : y = 0 ∨ y = π) (x : ℝ) :
    ‖chi T ((x:ℂ) + y * I)‖ = 1 := by
  have hmem : y ∈ Icc 0 π := by rcases hy with rfl|rfl <;> simp [pi_pos.le]
  have hz := ofReal_add_mul_I_mem x hmem
  have hg := chi_gap hT hz
  have hy' : sin ((x:ℂ) + y * I).im = 0 := by rcases hy with rfl|rfl <;> simp
  rw [hy', mul_zero] at hg
  have hh := (mul_eq_zero.mp hg).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (chi_den_ne hT hz)))
  nlinarith [norm_nonneg (chi T ((x:ℂ) + y * I))]

end TetrationEnergy.Single.Strip
