import TetrationEnergy.Single.General.Trig
import TetrationEnergy.Single.General.Phase

/-!
# Ordering the shifts by the principal angle

On (0,π/2] the logarithm of the reciprocal sinc has slopes between
zero and one. The increase of the imaginary part of β is therefore
bounded by the decrease of its real part. This controls the squared
norm and the two components of the quotient Λ/β.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

variable {L M : ℝ}

private theorem log_ratio_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (fun t => log (t / sin t)) ((sin x - x*cos x)/(x*sin x)) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have hp := hx.1
  refine (((hasDerivAt_id' x).fun_div (hasDerivAt_sin x) hs.ne').log
    (div_pos hp hs).ne').congr_deriv ?_
  field_simp

private theorem log_ratio_slope {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    (sin x - x*cos x)/(x*sin x) ∈ Icc (0:ℝ) 1 := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo
    (show x ∈ Ioo (-(π/2)) (π/2) from ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hx.1,hx.2⟩)
  have ht := lt_tan hx.1 hx.2
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hc] at ht
  have h₂ : x ≤ 2 := by linarith only [hx.2,pi_lt_four]
  have he : 1 - x ≤ cos x := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    linarith only [mul_le_mul_of_nonneg_left h₂ hx.1.le]
  refine ⟨div_nonneg (sub_nonneg.mpr ht.le) (mul_pos hx.1 hs).le,
    (div_le_one (mul_pos hx.1 hs)).mpr ?_⟩
  linarith only [mul_le_mul he (sin_le hx.1.le) hs.le hc.le]

theorem phase_ell_bounds (h₁ : Root L (θ L)) (h₂ : Root M (θ M))
    (ht : θ L ≤ θ M) (hm : θ M ≤ π/2) :
    ℓ L ≤ ℓ M ∧ ℓ M - ℓ L ≤ θ M - θ L := by
  rcases ht.eq_or_lt with he | he
  · simp [ℓ,he]
  have hi : Icc (θ L) (θ M) ⊆ Ioo 0 π :=
    fun _ hx => ⟨h₁.angle.1.trans_le hx.1,hx.2.trans_lt h₂.angle.2⟩
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope (fun t => log (t / sin t))
    (fun t => (sin t - t*cos t)/(t*sin t)) he
    (fun _ hy => (log_ratio_deriv (hi hy)).continuousAt.continuousWithinAt)
    (fun _ hy => log_ratio_deriv (hi (Ioo_subset_Icc_self hy)))
  have hb := log_ratio_slope (show x ∈ Ioo 0 (π/2) from
    ⟨h₁.angle.1.trans hx.1,hx.2.trans_le hm⟩)
  rw [hs] at hb
  have h₀ := (le_div_iff₀ (sub_pos.mpr he)).mp hb.1
  rw [zero_mul] at h₀
  exact ⟨sub_nonneg.mp h₀,
    (div_le_one (sub_pos.mpr he)).mp hb.2⟩

private theorem norm_ratio_order {z w : ℂ} (hb : 3/4 ≤ w.re) (ha : w.re ≤ z.re)
    (ht : z.re ≤ 1) (hx : 0 ≤ z.im) (hy : z.im ≤ w.im) (hm : w.im ≤ 1/8)
    (hd : w.im - z.im ≤ z.re - w.re) :
    Complex.normSq w ≤ Complex.normSq z ∧
      z.re * Complex.normSq w ≤ w.re * Complex.normSq z := by
  have h₀ : 0 ≤ w.re := by linarith only [hb]
  have h₁ := sub_nonneg.mpr ha
  have h₂ := hx.trans hy
  have hR : 5/4 * (z.re - w.re) ≤ Complex.normSq z - Complex.normSq w := by
    have hr := mul_le_mul_of_nonneg_left (show 3/2 ≤ z.re + w.re by linarith only [hb,ha]) h₁
    have hi := mul_le_mul hd (show w.im + z.im ≤ 1/4 by linarith only [hy,hm])
      (add_nonneg h₂ hx) h₁
    rw [Complex.normSq_apply,Complex.normSq_apply]
    linarith only [hr,hi]
  have hS : Complex.normSq w ≤ 5/4 * w.re := by
    rw [Complex.normSq_apply]
    linarith only [mul_le_mul_of_nonneg_left (ha.trans ht) h₀,mul_le_mul hm hm h₂
      (by norm_num : (0:ℝ) ≤ 1/8),hb]
  refine ⟨sub_nonneg.mp ((mul_nonneg (by norm_num) h₁).trans hR),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hR h₀,mul_le_mul_of_nonneg_right hS h₁]

theorem phase_vertical_ratio (h : Root L (θ L)) :
    δ L = 2*π * ((β L).re / Complex.normSq (β L) - 1) := by
  rw [phase_vertical h,div_eq_iff (phase_norm_pos h).ne',mul_assoc,sub_mul,
    div_mul_cancel₀ _ (phase_norm_pos h).ne',one_mul,Complex.normSq_apply,beta_re,beta_im]
  field_simp
  ring

theorem phase_order (h₁ : Root L (θ L)) (h₂ : Root M (θ M))
    (ht : θ L ≤ θ M) (hm : θ M ≤ π/2) :
    ℓ L ≤ ℓ M ∧ Complex.normSq (β M) ≤ Complex.normSq (β L) ∧
      u L ≤ u M ∧ δ L ≤ δ M := by
  obtain ⟨he,he'⟩ := phase_ell_bounds h₁ h₂ ht hm
  have hp : 0 < ℓ L := (ell_quadratic h₁.angle.1 (ht.trans hm)).1
  have h₂' : θ M ≤ 2 := by linarith only [hm,pi_lt_four]
  have hl : ℓ M ≤ θ M / 2 := by
    refine (ell_quadratic h₂.angle.1 hm).2.trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₂' h₂.angle.1.le]
  have hb : 3/4 ≤ (β M).re := by
    have hh : θ M / (2*π) ≤ 1/4 := (div_le_iff₀ two_pi_pos).mpr (by linarith only [hm])
    rw [beta_re]
    linarith only [hh]
  have ha : (β M).re ≤ (β L).re := by
    rw [beta_re,beta_re]
    exact sub_le_sub_left (div_le_div_of_nonneg_right ht two_pi_pos.le) _
  have hr : (β L).re ≤ 1 := by
    rw [beta_re]
    exact sub_le_self _ (div_nonneg h₁.angle.1.le two_pi_pos.le)
  have hx : 0 ≤ (β L).im := by
    rw [beta_im]
    exact (div_pos hp two_pi_pos).le
  have hy : (β L).im ≤ (β M).im := by
    rw [beta_im,beta_im]
    exact div_le_div_of_nonneg_right he two_pi_pos.le
  have hi : (β M).im ≤ 1/8 := by
    rw [beta_im,div_le_iff₀ two_pi_pos]
    linarith only [hl,hm]
  have hd : (β M).im - (β L).im ≤ (β L).re - (β M).re := by
    have hh := div_le_div_of_nonneg_right he' two_pi_pos.le
    rw [sub_div,sub_div] at hh
    rw [beta_im,beta_im,beta_re,beta_re]
    linarith only [hh]
  obtain ⟨hn,hq⟩ := norm_ratio_order hb ha hr hx hy hi hd
  refine ⟨he,hn,?_,?_⟩
  · rw [phase_horizontal h₁,phase_horizontal h₂]
    exact div_le_div₀ (hp.le.trans he) he (phase_norm_pos h₂) hn
  rw [phase_vertical_ratio h₁,phase_vertical_ratio h₂]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right ((div_le_div_iff₀ (phase_norm_pos h₁) (phase_norm_pos h₂)).mpr hq) _)
    two_pi_pos.le

end TetrationEnergy.Single.Fixed
