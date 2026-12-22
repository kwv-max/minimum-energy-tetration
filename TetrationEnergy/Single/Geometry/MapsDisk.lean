import TetrationEnergy.Single.Montel.MontelStrip
import TetrationEnergy.Single.Warp.Warp
import TetrationEnergy.Single.Contour.ContourStrip

/-!
# Inverse of the strip parametrization on the closed disk

Rotating the half-plane by -i before taking a principal logarithm
keeps both boundary arcs inside the domain of analyticity. The inverse
therefore works on the whole closed disk except the two corners.
-/
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real
open Complex (I)
open scoped ComplexConjugate
variable {T : ℝ} {w z : ℂ}

abbrev a (T : ℝ) := circleMap 0 1 T
abbrev b (T : ℝ) := circleMap 0 1 (-T)
abbrev frac (T : ℝ) := Corner.parameter (a T)

def logParam (T : ℝ) (w : ℂ) : ℂ := Complex.log (-I * frac T w) + π/2 * I

theorem a_norm (T : ℝ) : ‖a T‖ = 1 := by simp [a]
theorem b_norm (T : ℝ) : ‖b T‖ = 1 := by simp [b]
theorem a_ne (T : ℝ) : a T ≠ 0 := norm_ne_zero_iff.mp ((a_norm T).trans_ne one_ne_zero)
theorem b_ne (T : ℝ) : b T ≠ 0 := norm_ne_zero_iff.mp ((b_norm T).trans_ne one_ne_zero)
theorem a_mul_b (T : ℝ) : a T * b T = 1 := Contour.circle_mul_neg T
theorem a_inv (T : ℝ) : (a T)⁻¹ = b T := inv_eq_of_mul_eq_one_right (a_mul_b T)

theorem a_ne_b (hT : T ∈ Ioo (0 : ℝ) π) : a T ≠ b T := by
  intro he
  have hi := congrArg Complex.im he
  rw [a, b, circleMap_zero_im, circleMap_zero_im, sin_neg] at hi
  linarith [sin_pos_of_mem_Ioo hT]

theorem one_sub_sq (hT : T ∈ Ioo (0 : ℝ) π) : 1 - (a T)^2 ≠ 0 := by
  rw [← a_mul_b T, sq, ← mul_sub]
  exact mul_ne_zero (a_ne _) (sub_ne_zero.mpr (a_ne_b hT).symm)

theorem frac_den (hw : w ≠ b T) : 1 - a T * w ≠ 0 := by
  rw [← a_mul_b T, ← mul_sub]
  exact mul_ne_zero (a_ne _) (sub_ne_zero.mpr hw.symm)

theorem frac_ne (hw : w ∈ away T) : frac T w ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (show a T ≠ w from fun e => hw.2 (Or.inl e.symm)))
    (frac_den (fun e => hw.2 (Or.inr e)))

theorem frac_analytic (hw : w ≠ b T) : AnalyticAt ℂ (frac T) w :=
  (analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (frac_den hw)

theorem frac_involutive (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ≠ b T) :
    frac T (frac T w) = w := by
  have hn := frac_den hw
  have he : 1 - a T * frac T w = (1 - (a T)^2)/(1-a T*w) := by
    unfold frac Corner.parameter
    field_simp
    ring
  rw [frac, Corner.parameter, he, div_eq_iff (div_ne_zero (one_sub_sq hT) hn)]
  unfold Corner.parameter
  field_simp
  ring

theorem frac_im (T : ℝ) (w : ℂ) :
    (frac T w).im = sin T * (1-‖w‖^2) / ‖1-a T*w‖^2 := by
  have hai : (a T).im = sin T := by rw [a, circleMap_zero_im, one_mul]
  have hsq : (a T).re * (a T).re + (a T).im * (a T).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, a_norm, one_pow]
  rw [frac, Corner.parameter, Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq w, Complex.normSq_apply, ← hai]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im]
  congr 1
  linear_combination w.im * hsq

theorem frac_slit (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    -I * frac T w ∈ Complex.slitPlane := by
  have hp : 0 ≤ (-I * frac T w).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, frac_im]
    exact div_nonneg (mul_nonneg (sin_pos_of_mem_Ioo hT).le
      (by nlinarith [mem_closedBall_zero_iff.mp hw.1, norm_nonneg w])) (sq_nonneg _)
  rcases hp.eq_or_lt with e | hl
  · right
    intro he
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (frac_ne hw) (Complex.ext e.symm he)
  · exact Or.inl hl

theorem logParam_analytic (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    AnalyticAt ℂ (logParam T) w :=
  ((analyticAt_const.mul (frac_analytic (show w ≠ b T from fun e => hw.2 (Or.inr e)))).clog
    (frac_slit hT hw)).add analyticAt_const

theorem exp_logParam (hw : w ∈ away T) : Complex.exp (logParam T w) = frac T w := by
  rw [logParam, Complex.exp_add, Complex.exp_log
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (frac_ne hw)), Complex.exp_pi_div_two_mul_I]
  rw [neg_mul, neg_mul, mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_neg]

theorem logParam_mem (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    logParam T w ∈ Strip.closedStrip := by
  have hp : 0 ≤ (-I * frac T w).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, frac_im]
    exact div_nonneg (mul_nonneg (sin_pos_of_mem_Ioo hT).le
      (by nlinarith [mem_closedBall_zero_iff.mp hw.1, norm_nonneg w])) (sq_nonneg _)
  have hs := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hp)
  simp only [Strip.closedStrip, mem_setOf_eq, logParam, Complex.add_im, Complex.log_im,
    Complex.mul_I_im, Complex.div_ofNat_re, Complex.ofReal_re, mem_Icc]
  constructor <;> linarith

theorem chi_logParam (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    Strip.chi T (logParam T w) = w := by
  change frac T (Complex.exp (logParam T w)) = w
  rw [exp_logParam hw, frac_involutive hT (fun e => hw.2 (Or.inr e))]

theorem logParam_chi (hT : T ∈ Ioo (0 : ℝ) π) (hz : z ∈ Strip.closedStrip) :
    logParam T (Strip.chi T z) = z := by
  have hn : Complex.exp z ≠ b T := fun e => Strip.chi_den_ne hT hz
    (by rw [e]; exact sub_eq_zero.mpr (a_mul_b T).symm)
  have he : frac T (Strip.chi T z) = Complex.exp z := frac_involutive hT hn
  have hh : -I * Complex.exp z = Complex.exp (z - (π:ℂ)/2*I) := by
    rw [Complex.exp_sub, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I, mul_comm]
  rw [logParam, he, hh, Complex.log_exp, sub_add_cancel]
  · simp
    linarith [hz.1, pi_pos]
  · simp
    linarith [hz.2, pi_pos]

theorem logParam_open (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ disk) :
    logParam T w ∈ Strip.openStrip := by
  have hm := ball_subset_away T hw
  have hp : 0 < (frac T w).im := by
    rw [frac_im]
    exact div_pos (mul_pos (sin_pos_of_mem_Ioo hT)
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) (by decide))))
      (pow_pos (norm_pos_iff.mpr (frac_den (fun e => hm.2 (Or.inr e)))) 2)
  rw [← exp_logParam hm, Complex.exp_im] at hp
  have hs := pos_of_mul_pos_right hp (exp_pos _).le
  have hb := logParam_mem hT hm
  exact ⟨lt_of_le_of_ne hb.1 (fun e => hs.ne (by rw [← e, sin_zero])),
    lt_of_le_of_ne hb.2 (fun e => hs.ne (by rw [e, sin_pi]))⟩

theorem logParam_bij (hT : T ∈ Ioo (0 : ℝ) π) :
    BijOn (logParam T) disk Strip.openStrip :=
  ⟨fun _ hz => logParam_open hT hz, fun _ hw _ hz he =>
    (chi_logParam hT (ball_subset_away T hw)).symm.trans
      ((congrArg (Strip.chi T) he).trans (chi_logParam hT (ball_subset_away T hz))),
    fun _ hz => ⟨_, Strip.chi_mem_disk hT hz, logParam_chi hT (Strip.open_subset_closed hz)⟩⟩

theorem logParam_reflect (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    logParam T (conj w) = -conj (logParam T w) := by
  have hz := logParam_mem hT hw
  have hz' : -conj (logParam T w) ∈ Strip.closedStrip := by simpa [Strip.closedStrip] using hz
  rw [← logParam_chi hT hz', Strip.chi_reflect hT hz, chi_logParam hT hw]

theorem logParam_zero (hT : T ∈ Ioo (0 : ℝ) π) : logParam T 0 = T * I := by
  have hz : (T : ℂ) * I ∈ Strip.closedStrip := by
    simpa [Strip.closedStrip] using Ioo_subset_Icc_self hT
  have he : Strip.chi T ((T : ℂ)*I) = 0 := by
    rw [Strip.chi, circleMap_zero, Complex.ofReal_one, one_mul, sub_self, zero_div]
  rw [← logParam_chi hT hz, he]

theorem logParam_deriv (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    deriv (logParam T) w =
      ((a T ^ 2 - 1)/(1-a T * w)^2) / frac T w := by
  have hn : w ≠ b T := fun e => hw.2 (Or.inr e)
  have hd : HasDerivAt (frac T) ((a T ^ 2 - 1)/(1-a T * w)^2) w := by
    have hh := ((hasDerivAt_id' w).const_sub (a T)).div
      (((hasDerivAt_id' w).const_mul (a T)).const_sub 1) (frac_den hn)
    exact hh.congr_deriv (by ring)
  have hl := (((hd.const_mul (-I)).clog (frac_slit hT hw)).add_const
    ((π:ℂ)/2 * I)).deriv
  exact hl.trans (mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero))

theorem logParam_regular (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    deriv (logParam T) w ≠ 0 := by
  rw [logParam_deriv hT hw]
  exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp (one_sub_sq hT)).symm)
    (pow_ne_zero 2 (frac_den (fun e => hw.2 (Or.inr e))))) (frac_ne hw)

theorem logParam_deriv_zero (hT : T ∈ Ioo (0 : ℝ) π) :
    deriv (logParam T) 0 = 2 * I * sin T := by
  have he : a T - b T = 2 * I * sin T := by
    apply Complex.ext <;> simp only [a, b, Complex.sub_re, Complex.sub_im, circleMap_zero_re,
      circleMap_zero_im, Real.cos_neg, Real.sin_neg, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat] <;> ring
  rw [logParam_deriv hT (ball_subset_away T (mem_ball_self zero_lt_one)), mul_zero, sub_zero,
    one_pow, div_one, frac, Corner.parameter_zero, ← he, div_eq_iff (a_ne T)]
  linear_combination a_mul_b T

theorem frac_re_circle (T : ℝ) (hw : ‖w‖ = 1) :
    (frac T w).re = 2 * (cos T - w.re) / ‖1-a T*w‖^2 := by
  have ha : (a T).re = cos T := by rw [a, circleMap_zero_re, one_mul]
  have h1 : (a T).re * (a T).re + (a T).im * (a T).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, a_norm, one_pow]
  have h2 : w.re*w.re + w.im*w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  rw [frac, Corner.parameter, Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq, ← ha]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im]
  congr 1
  linear_combination (a T).re * h2 - w.re * h1

theorem logParam_arc (hT : T ∈ Ioo (0 : ℝ) π)
    (hw : w ∈ sphere (0 : ℂ) 1 \ corners T) :
    (logParam T w).im = if w.re < cos T then 0 else π := by
  have hm : w ∈ away T := ⟨sphere_subset_closedBall hw.1, hw.2⟩
  have hh := mem_sphere_zero_iff_norm.mp hw.1
  have hp := logParam_mem hT hm
  have hs : Real.sin (logParam T w).im = 0 := by
    apply mul_left_cancel₀ (exp_pos (logParam T w).re).ne'
    rw [← Complex.exp_im, exp_logParam hm, frac_im, hh, one_pow, sub_self, mul_zero, zero_div,
      mul_zero]
  have he := frac_re_circle T hh
  rw [← exp_logParam hm, Complex.exp_re] at he
  have hq := sq_pos_of_pos (norm_pos_iff.mpr (frac_den (show w ≠ b T from
    fun e => hw.2 (Or.inr e))))
  rw [eq_div_iff hq.ne'] at he
  rcases hp.1.eq_or_lt with hl | hl
  · rw [← hl, Real.cos_zero, mul_one] at he
    rw [if_pos (show w.re < cos T by nlinarith [mul_pos (exp_pos (logParam T w).re) hq])]
    exact hl.symm
  have hr : (logParam T w).im = π :=
    hp.2.eq_or_lt.resolve_right (fun h => (sin_pos_of_pos_of_lt_pi hl h).ne hs.symm)
  rw [hr, Real.cos_pi, mul_neg_one, neg_mul] at he
  rw [if_neg (show ¬w.re < cos T by nlinarith [mul_pos (exp_pos (logParam T w).re) hq])]
  exact hr

theorem logParam_left (hT : T ∈ Ioo (0 : ℝ) π) :
    Tendsto (fun w => (logParam T w).re) (𝓝[away T] (a T)) atBot := by
  have hf := (frac_analytic (a_ne_b hT)).continuousAt.norm
  have ht : Tendsto (fun w => ‖frac T w‖) (𝓝[away T] (a T)) (𝓝 0) := by
    simpa [frac, Corner.parameter] using (hf.continuousWithinAt (s := away T)).tendsto
  have ht' : Tendsto (fun w => ‖frac T w‖) (𝓝[away T] (a T)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, by
      filter_upwards [self_mem_nhdsWithin] with w hw using norm_pos_iff.mpr (frac_ne hw)⟩
  apply (Real.tendsto_log_nhdsGT_zero.comp ht').congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  change Real.log ‖frac T w‖ = _
  rw [← exp_logParam hw, Complex.norm_exp, Real.log_exp]

theorem logParam_right (hT : T ∈ Ioo (0 : ℝ) π) :
    Tendsto (fun w => (logParam T w).re) (𝓝[away T] (b T)) atTop := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[away T] (b T)) (𝓝[away T] (a T)) := by
    have he : conj (b T) = a T := by rw [b, conj_circleMap_zero, neg_neg]
    rw [← he]
    exact Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hw => Contour.conj_away hw)
  apply (tendsto_neg_atBot_atTop.comp ((logParam_left hT).comp hc)).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Function.comp_apply, logParam_reflect hT hw, Complex.neg_re, Complex.conj_re, neg_neg]

end TetrationEnergy.Single.Maps
