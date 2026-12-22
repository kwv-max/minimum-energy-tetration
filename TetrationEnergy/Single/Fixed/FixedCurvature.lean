import TetrationEnergy.Single.Fixed.FixedGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Curvature on the full interval, without summing the sine product.
The key scalar inequality is sin³ x > x³ cos x on (0, π/2). -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set Filter
open scoped Topology

def F (x : ℝ) : ℝ := log (sinc x)

def slopeF (x : ℝ) : ℝ := cos x / sin x - 1/x

def curvature (x : ℝ) : ℝ := 1/sin x^2 - 1/x^2

private theorem sin_pos {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])

private theorem cos_pos {x : ℝ} (hx : x ∈ Ico 0 (π/2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos],hx.2⟩

theorem sinc_positive {x : ℝ} (hx : x ∈ Ico 0 (π/2)) : 0 < sinc x := by
  rcases hx.1.eq_or_lt with he | h
  · rw [← he, sinc_zero]
    exact zero_lt_one
  · rw [sinc_of_ne_zero h.ne']
    exact div_pos (sin_pos ⟨h,hx.2⟩) h

theorem F_continuous : ContinuousOn F (Ico 0 (π/2)) :=
  continuous_sinc.continuousOn.log fun _ hx => (sinc_positive hx).ne'

@[simp] theorem F_zero : F 0 = 0 := by simp [F]

theorem F_deriv {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : HasDerivAt F (slopeF x) x := by
  have hs := sin_pos hx
  have hp := hx.1
  have h := ((hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hp.ne').log (div_pos hs hp).ne'
  have he : F =ᶠ[𝓝 x] (fun y => log (sin y/y)) := by
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [F,sinc_of_ne_zero hy.ne']
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  unfold slopeF
  field_simp

theorem slopeF_neg {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : slopeF x < 0 := by
  have hc := cos_pos (Ioo_subset_Ico_self hx)
  have h := lt_tan hx.1 hx.2
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
  rw [slopeF, sub_neg, div_lt_div_iff₀ (sin_pos hx) hx.1, one_mul, mul_comm]
  exact h

theorem F_decreasing : StrictAntiOn F (Ico 0 (π/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) F_continuous
  rw [interior_Ico]
  intro x hx
  rw [(F_deriv hx).deriv]
  exact slopeF_neg hx

theorem slopeF_deriv {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt slopeF (-curvature x) x := by
  have hs := sin_pos hx
  have hp := hx.1
  have h := ((hasDerivAt_cos x).fun_div (hasDerivAt_sin x) hs.ne').fun_sub
    ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hp.ne')
  refine h.congr_deriv ?_
  unfold curvature
  field_simp
  nlinarith only [congrArg (fun y : ℝ => x^2*y) (sin_sq_add_cos_sq x)]

private def auxiliary (x : ℝ) := x * (3*cos x^2 + sin x^2) - 3 * sin x * cos x

private theorem auxiliary_deriv (x : ℝ) : HasDerivAt auxiliary
    (4*sin x * (sin x - x*cos x)) x := by
  have h := ((hasDerivAt_id' x).fun_mul
    ((((hasDerivAt_cos x).pow 2).const_mul 3).fun_add ((hasDerivAt_sin x).pow 2))).fun_sub
    (((hasDerivAt_sin x).const_mul 3).fun_mul (hasDerivAt_cos x))
  refine h.congr_deriv ?_
  norm_num
  ring

private theorem auxiliary_pos {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < auxiliary x := by
  have hm : StrictMonoOn auxiliary (Ico 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t _ =>
      (auxiliary_deriv t).continuousAt.continuousWithinAt)
    rw [interior_Ico]
    intro t ht
    rw [(auxiliary_deriv t).deriv]
    have hc := cos_pos (Ioo_subset_Ico_self ht)
    have h := lt_tan ht.1 ht.2
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
    exact mul_pos (mul_pos (by norm_num) (sin_pos ht)) (sub_pos.mpr h)
  simpa [auxiliary] using hm (left_mem_Ico.mpr pi_div_two_pos) (Ioo_subset_Ico_self hx) hx.1

theorem sin_cubed {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : x^3 * cos x < sin x^3 := by
  have hm : StrictMonoOn (fun t => 3*F t - log (cos t)) (Ico 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · exact (continuousOn_const.mul F_continuous).sub
        (continuous_cos.continuousOn.log fun _ ht => (cos_pos ht).ne')
    rw [interior_Ico]
    intro t ht
    have hc := cos_pos (Ioo_subset_Ico_self ht)
    have hs := sin_pos ht
    have hp := ht.1
    have hd := ((F_deriv ht).const_mul 3).fun_sub ((hasDerivAt_cos t).log hc.ne')
    rw [hd.deriv]
    have he : 3*slopeF t - -sin t/cos t = auxiliary t / (t * sin t * cos t) := by
      unfold slopeF auxiliary
      field_simp
      ring
    rw [he]
    exact div_pos (auxiliary_pos ht) (by positivity)
  have h := hm (left_mem_Ico.mpr pi_div_two_pos) (Ioo_subset_Ico_self hx) hx.1
  simp only [F_zero, cos_zero, log_one, mul_zero, sub_zero, sub_pos] at h
  have hc := cos_pos (Ioo_subset_Ico_self hx)
  have hp := hx.1
  have he : log (cos x) < log (sinc x ^ 3) := by
    rw [log_pow]
    norm_num
    exact h
  have hlt := (log_lt_log_iff hc (pow_pos (sinc_positive (Ioo_subset_Ico_self hx)) _)).mp he
  rw [sinc_of_ne_zero hp.ne', div_pow, lt_div_iff₀ (pow_pos hp _), mul_comm] at hlt
  exact hlt

theorem curvature_pos {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < curvature x := by
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos (sin_pos hx) _)
    (pow_lt_pow_left₀ (sin_lt hx.1) (sin_pos hx).le (by decide : (2:ℕ) ≠ 0)))

theorem curvature_deriv {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt curvature (2 * (sin x^3 - x^3*cos x) / (x^3*sin x^3)) x := by
  have hp := hx.1
  have hs := sin_pos hx
  have h := ((hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_sin x).pow 2)
    (pow_ne_zero _ hs.ne')).fun_sub
    ((hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).pow 2) (pow_ne_zero _ hp.ne'))
  refine h.congr_deriv ?_
  norm_num
  field_simp
  ring

theorem curvature_increasing : StrictMonoOn curvature (Ioo 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hx => (curvature_deriv hx).continuousAt.continuousWithinAt)
  intro t ht
  have h := interior_subset ht
  rw [(curvature_deriv h).deriv]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (sin_cubed h)))
    (mul_pos (pow_pos h.1 _) (pow_pos (sin_pos h) _))

theorem slopeF_decreasing : StrictAntiOn slopeF (Ioo 0 (π/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun _ hx => (slopeF_deriv hx).continuousAt.continuousWithinAt)
  intro t ht
  have h := interior_subset ht
  rw [(slopeF_deriv h).deriv]
  exact neg_neg_of_pos (curvature_pos h)

theorem Certificate.theta_mem {L : ℝ} (h : Certificate L) : θ L ∈ Ioo 0 (π/2) :=
  ⟨h.root.angle.1, by linarith only [h.theta.2, pi_gt_three]⟩

theorem Certificate.curvature_bound {L x : ℝ} (h : Certificate L) (hx : x ∈ Ioc 0 (θ L)) :
    0 < curvature x ∧ curvature x < 0.52 := by
  have ht : x ∈ Ioo 0 (π/2) := ⟨hx.1, hx.2.trans_lt h.theta_mem.2⟩
  exact ⟨curvature_pos ht,
    (curvature_increasing.monotoneOn ht h.theta_mem hx.2).trans_lt h.curvature_end.2⟩

theorem Certificate.slope_difference {L x y : ℝ} (h : Certificate L)
    (hx : x ∈ Ioc 0 (θ L)) (hy : y ∈ Ioc 0 (θ L)) :
    |slopeF x - slopeF y| ≤ 0.52 * |x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hmem : ∀ z ∈ Icc x y, z ∈ Ioc 0 (θ L) :=
    fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans hy.2⟩
  have hd : ∀ z ∈ Icc x y, HasDerivAt slopeF (-curvature z) z := by
    intro z hz
    exact slopeF_deriv ⟨(hmem z hz).1, (hmem z hz).2.trans_lt h.theta_mem.2⟩
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope slopeF (fun t => -curvature t)
    hlt (fun _ hz => (hd _ hz).continuousAt.continuousWithinAt)
    (fun _ hz => hd _ (Ioo_subset_Icc_self hz))
  have hm := h.curvature_bound (hmem c (Ioo_subset_Icc_self hc))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc'
  rw [abs_sub_comm, abs_sub_comm x, ← hc', abs_mul, abs_neg, abs_of_pos hm.1]
  exact mul_le_mul_of_nonneg_right hm.2.le (abs_nonneg _)

/-- Sharp scalar bound for the logistic derivative times |2p−1|. -/
theorem logistic_factor (p : ℝ) : p*(1-p)*|2*p-1| ≤ 1/(6*√3) := by
  let v := |2*p-1|
  have hv : 0 ≤ v := abs_nonneg _
  have hs : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have hv2 : v^2 = (2*p-1)^2 := sq_abs _
  have h := mul_nonneg (sq_nonneg (√3*v-1)) (show 0 ≤ √3*v+2 by positivity)
  rw [le_div_iff₀ (by positivity)]
  change p*(1-p)*v*(6*√3) ≤ 1
  linarith only [h,congrArg (fun a : ℝ => a*√3*v^3) hs,
    congrArg (fun a : ℝ => a*√3*v) hv2]

end TetrationEnergy.Single.Fixed
