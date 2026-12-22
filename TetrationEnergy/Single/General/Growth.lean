import TetrationEnergy.Single.General.Monotone
import TetrationEnergy.Single.General.SincLower

/-!
# Quadratic growth of the parameters in the welding estimates

All three quotients increase strictly up to the right angle. We first
bound the cotangent expression. Cauchy's mean value theorem with the
comparison function x ↦ x² then transfers strict increase to the two
logarithmic expressions, with no loss at the origin.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

variable {t : ℝ}

private theorem growth_sin_pos (ht : t ∈ Ioc 0 (π/2)) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (half_lt_self pi_pos))

private theorem positive_gap (ht : t ∈ Ioo 0 (π/2)) : 0 < sin t - t*cos t := by
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ht.1,ht.2⟩)
  have h := lt_tan ht.1 ht.2
  rwa [tan_eq_sin_div_cos,lt_div_iff₀ hc,← sub_pos] at h

private theorem increasing_from_zero {f g : ℝ → ℝ}
    (hz : f 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x)
    (hp : ∀ x ∈ Ioo 0 (π/2), 0 < g x) : ∀ x ∈ Ioc 0 (π/2), 0 < f x := by
  have hm : StrictMonoOn f (Icc 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun x hx => (hd x).deriv.symm ▸ hp x hx
  exact fun x hx => hz.symm.trans_lt
    (hm (left_mem_Icc.mpr pi_div_two_pos.le) (Ioc_subset_Icc_self hx) hx.1)

private theorem A_sq_lower (ht : t ∈ Ioc 0 (π/2)) :
    1/3 < (1 - t*cos t/sin t)/t^2 := by
  let f (x : ℝ) := sin x - x*cos x - x^2/3*sin x
  have hd (x : ℝ) : HasDerivAt f (x/3 * (sin x - x*cos x)) x := by
    have h := ((hasDerivAt_id' x).pow 2).div_const 3
    refine (((hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x))).fun_sub
      (h.fun_mul (hasDerivAt_sin x))).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have h := increasing_from_zero (by simp [f]) hd (fun x hx =>
    mul_pos (div_pos hx.1 (by norm_num)) (positive_gap hx)) t ht
  rw [lt_div_iff₀ (pow_pos ht.1 _),lt_sub_comm,div_lt_iff₀ (growth_sin_pos ht)]
  unfold f at h
  linarith only [h]

private theorem growth_numerator (t : ℝ) (ht : t ∈ Ioc 0 (π/2)) :
    0 < t^2 + t*sin t*cos t - 2*sin t^2 := by
  let f (x : ℝ) := x^2 + x*sin x*cos x - 2*sin x^2
  let g (x : ℝ) := x*(3*cos x^2 + sin x^2) - 3*sin x*cos x
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have i := hasDerivAt_id' x
    have a := hasDerivAt_sin x
    have b := hasDerivAt_cos x
    refine (((i.pow 2).fun_add ((i.fun_mul a).fun_mul b)).fun_sub
      ((a.pow 2).const_mul 2)).congr_deriv ?_
    norm_num [g]
    linear_combination -2*x * (sin_sq_add_cos_sq x)
  have hd' (x : ℝ) : HasDerivAt g (4*sin x*(sin x - x*cos x)) x := by
    have a := hasDerivAt_sin x
    have b := hasDerivAt_cos x
    refine (((hasDerivAt_id' x).fun_mul (((b.pow 2).const_mul 3).fun_add (a.pow 2))).fun_sub
      ((a.const_mul 3).fun_mul b)).congr_deriv ?_
    norm_num
    ring
  have hg := increasing_from_zero (by simp [g]) hd' fun x hx =>
    mul_pos (mul_pos (by norm_num) (growth_sin_pos (Ioo_subset_Ioc_self hx))) (positive_gap hx)
  exact increasing_from_zero (by simp [f]) hd (fun x hx => hg x (Ioo_subset_Ioc_self hx)) t ht

theorem A_sq_strict :
    StrictMonoOn (fun x => (1 - x*cos x/sin x)/x^2) (Ioc 0 (π/2)) := by
  have hd (x : ℝ) (hx : x ∈ Ioc 0 (π/2)) :
      HasDerivAt (fun y => (1 - y*cos y/sin y)/y^2)
        ((x^2 + x*sin x*cos x - 2*sin x^2)/(x^3*sin x^2)) x := by
    have hs := growth_sin_pos hx
    have hp := hx.1
    refine (((hasDerivAt_const x (1:ℝ)).fun_sub (scaled_cot_deriv hx)).fun_div
      ((hasDerivAt_id' x).pow 2) (pow_ne_zero _ hp.ne')).congr_deriv ?_
    norm_num
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hm := interior_subset hx
  rw [(hd x hm).deriv]
  exact div_pos (growth_numerator x hm)
    (mul_pos (pow_pos hm.1 _) (pow_pos (growth_sin_pos hm) _))

theorem A_sq_bounds (hp : 0 < t) (ht : t ≤ π/2) :
    1/3 ≤ (1 - t*cos t/sin t)/t^2 ∧ (1 - t*cos t/sin t)/t^2 ≤ 4/π^2 := by
  refine ⟨(A_sq_lower ⟨hp,ht⟩).le,?_⟩
  refine (A_sq_strict.monotoneOn ⟨hp,ht⟩ (right_mem_Ioc.mpr pi_div_two_pos) ht).trans_eq ?_
  rw [cos_pi_div_two,mul_zero,zero_div,sub_zero]
  field_simp
  ring

private theorem quadratic_mean {f u : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 (π/2))) (h₀ : f 0 = 0)
    (hd : ∀ x ∈ Ioo 0 (π/2), HasDerivAt f (x * u x) x)
    (ht : t ∈ Ioc 0 (π/2)) : ∃ x ∈ Ioo 0 t, 2*f t = t^2 * u x := by
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun y => y * u y) ht.1
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun y hy => hd y ⟨hy.1,hy.2.trans_le ht.2⟩)
    (fun y => y^2) (fun y => 2*y) (by fun_prop)
    (fun y _ => by simpa using! (hasDerivAt_id' y).pow 2)
  refine ⟨x,hx,mul_left_cancel₀ hx.1.ne' ?_⟩
  rw [h₀] at he
  linarith only [he]

private theorem quadratic_ratio_strict {f u : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 (π/2))) (h₀ : f 0 = 0)
    (hd : ∀ x ∈ Ioo 0 (π/2), HasDerivAt f (x * u x) x)
    (hu : StrictMonoOn u (Ioc 0 (π/2))) :
    StrictMonoOn (fun x => f x / x^2) (Ioc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    ((hc.mono Ioc_subset_Icc_self).div (by fun_prop) (fun _ hx => pow_ne_zero _ hx.1.ne'))
  rw [interior_Ioc]
  intro x hx
  obtain ⟨y,hy,he⟩ := quadratic_mean hc h₀ hd (Ioo_subset_Ioc_self hx)
  have hh := hu ⟨hy.1,(hy.2.trans hx.2).le⟩ (Ioo_subset_Ioc_self hx) hy.2
  have hpow : HasDerivAt (fun z => z^2) (2*x) x := by simpa using! (hasDerivAt_id' x).pow 2
  rw [((hd x hx).div hpow (pow_ne_zero _ hx.1.ne')).deriv]
  apply div_pos _ (pow_pos (pow_pos hx.1 _) _)
  linarith only [mul_lt_mul_of_pos_left hh (pow_pos hx.1 3),congrArg (fun z => x*z) he]

private theorem growth_ell_cont :
    ContinuousOn (fun x => log (x / sin x)) (Icc 0 (π/2)) := by
  have he : (fun x => log (x / sin x)) = (fun x => -log (sinc x)) := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    rw [sinc_of_ne_zero hx,← log_inv,inv_div]
  rw [he]
  refine (continuous_sinc.continuousOn.log ?_).neg
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · rw [← h,sinc_zero]
    exact one_ne_zero
  rw [sinc_of_ne_zero h.ne']
  exact (div_pos (growth_sin_pos ⟨h,hx.2⟩) h).ne'

theorem ell_growth_deriv (ht : t ∈ Ioc 0 (π/2)) :
    HasDerivAt (fun x => log (x / sin x)) (t * ((1 - t*cos t/sin t)/t^2)) t := by
  have hs := growth_sin_pos ht
  have hp := ht.1
  refine (((hasDerivAt_id' t).fun_div (hasDerivAt_sin t) hs.ne').log
    (div_pos hp hs).ne').congr_deriv ?_
  field_simp

theorem ell_sq_strict :
    StrictMonoOn (fun x => log (x / sin x) / x^2) (Ioc 0 (π/2)) :=
  quadratic_ratio_strict growth_ell_cont (by simp)
    (fun _ hx => ell_growth_deriv (Ioo_subset_Ioc_self hx)) A_sq_strict

theorem ell_sq_bounds (hp : 0 < t) (ht : t ≤ π/2) :
    1/6 ≤ log (t / sin t) / t^2 ∧ log (t / sin t) / t^2 ≤ 4*log (π/2)/π^2 := by
  constructor
  · rw [le_div_iff₀ (pow_pos hp _)]
    linarith only [ell_lower_quartic hp (ht.trans_lt (half_lt_self pi_pos)),pow_nonneg hp.le 4]
  refine (ell_sq_strict.monotoneOn ⟨hp,ht⟩ (right_mem_Ioc.mpr pi_div_two_pos) ht).trans_eq ?_
  rw [sin_pi_div_two,div_one]
  field_simp
  ring

theorem ell_sq_endpoint_lt : 4*log (π/2)/π^2 < 0.184 := by
  have he : 1.571 ≤ exp 0.452 := by apply exp_lower <;> norm_num [ePoly]
  have hl : log (π/2) < 0.452 := (log_lt_iff_lt_exp pi_div_two_pos).mpr
    (lt_of_lt_of_le (by linarith only [pi_lt_d4]) he)
  rw [div_lt_iff₀ (pow_pos pi_pos _)]
  linarith only [hl,pow_le_pow_left₀ (by norm_num : 0 ≤ (3.14:ℝ)) pi_gt_d2.le 2]

/-- The derivative of the central logarithmic distortion, divided by
the angle, is itself the normalized integral of an increasing weight. -/
private theorem exp_ell_sq_strict :
    StrictMonoOn (fun x => (exp (log (x / sin x)) - 1) / x^2) (Ioc 0 (π/2)) := by
  refine quadratic_ratio_strict (f := fun x => exp (log (x / sin x)) - 1)
    ((continuous_exp.comp_continuousOn growth_ell_cont).sub continuousOn_const) (by simp)
    (u := fun x => exp (log (x / sin x)) * ((1 - x*cos x/sin x)/x^2)) ?_ ?_
  · intro x hx
    refine ((ell_growth_deriv (Ioo_subset_Ioc_self hx)).exp.sub_const 1).congr_deriv ?_
    ring
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (A_sq_strict hx hy hxy) (exp_pos _) |>.trans_le
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ell_strict hx hy hxy).le)
      ((by norm_num : (0:ℝ) ≤ 1/3).trans (A_sq_bounds hy.1 hy.2).1))

private def jAux (x : ℝ) := log (x / sin x) - 2*log ((x/2) / sin (x/2))

private theorem half_mem (ht : t ∈ Ioc 0 (π/2)) : t/2 ∈ Ioc 0 (π/2) :=
  ⟨half_pos ht.1,(half_lt_self ht.1).le.trans ht.2⟩

private theorem growth_cos_half (ht : t ∈ Ioc 0 (π/2)) : 0 < cos (t/2) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (half_pos ht.1),
    (half_lt_self ht.1).trans_le ht.2⟩

theorem j_eq_ell_sub (hp : 0 < t) (ht : t ≤ π/2) :
    log (tan (t/2) / (t/2)) = log (t / sin t) - 2*log ((t/2) / sin (t/2)) := by
  have hs := growth_sin_pos ⟨hp,ht⟩
  have hs' := growth_sin_pos (half_mem ⟨hp,ht⟩)
  have hc := growth_cos_half ⟨hp,ht⟩
  have hl : log (((t/2) / sin (t/2))^2) = 2 * log ((t/2) / sin (t/2)) := by
    rw [log_pow]
    norm_num
  rw [← hl,← log_div (div_pos hp hs).ne' (pow_ne_zero _ (div_pos (half_pos hp) hs').ne')]
  congr 1
  rw [tan_eq_sin_div_cos,show sin t = 2*sin (t/2)*cos (t/2) by
    rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero]]
  field_simp

private theorem jAux_cont : ContinuousOn jAux (Icc 0 (π/2)) := by
  have h : MapsTo (fun x : ℝ => x/2) (Icc 0 (π/2)) (Icc 0 (π/2)) :=
    fun _ hx => ⟨div_nonneg hx.1 (by norm_num),(half_le_self hx.1).trans hx.2⟩
  exact growth_ell_cont.sub
    (continuousOn_const.mul (growth_ell_cont.comp (by fun_prop) h))

private theorem jAux_deriv (t : ℝ) (ht : t ∈ Ioo 0 (π/2)) :
    HasDerivAt jAux (t * ((exp (log (t / sin t)) - 1) / t^2)) t := by
  have hx := Ioo_subset_Ioc_self ht
  have hp := ht.1
  have hs := growth_sin_pos hx
  have hs' := growth_sin_pos (half_mem hx)
  have hc := growth_cos_half hx
  have hd := (ell_growth_deriv (half_mem hx)).comp t ((hasDerivAt_id' t).div_const 2)
  refine ((ell_growth_deriv hx).fun_sub (hd.const_mul 2)).congr_deriv ?_
  rw [exp_log (div_pos hp hs),show sin t = 2*sin (t/2)*cos (t/2) by
    rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero],
    show cos t = 2*cos (t/2)^2 - 1 by rw [← cos_two_mul,mul_div_cancel₀ _ two_ne_zero]]
  field_simp
  ring

theorem j_sq_strict :
    StrictMonoOn (fun x => log (tan (x/2)/(x/2)) / x^2) (Ioc 0 (π/2)) := by
  have h := quadratic_ratio_strict jAux_cont (by simp [jAux]) jAux_deriv exp_ell_sq_strict
  intro x hx y hy hxy
  dsimp only
  rw [j_eq_ell_sub hx.1 hx.2,j_eq_ell_sub hy.1 hy.2]
  exact h hx hy hxy

theorem j_sq_bounds (hp : 0 < t) (ht : t ≤ π/2) :
    1/12 ≤ log (tan (t/2)/(t/2)) / t^2 ∧
      log (tan (t/2)/(t/2)) / t^2 ≤ 4*log (4/π)/π^2 := by
  constructor
  · obtain ⟨x,hx,he⟩ := quadratic_mean jAux_cont (by simp [jAux]) jAux_deriv
      (show t ∈ Ioc 0 (π/2) from ⟨hp,ht⟩)
    have hlo : 1/6 ≤ (exp (log (x / sin x)) - 1) / x^2 :=
      (ell_sq_bounds hx.1 (hx.2.le.trans ht)).1.trans
        (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (add_one_le_exp _)) (sq_nonneg x))
    rw [j_eq_ell_sub hp ht,le_div_iff₀ (pow_pos hp _)]
    unfold jAux at he
    linarith only [he,mul_le_mul_of_nonneg_left hlo (sq_nonneg t)]
  refine (j_sq_strict.monotoneOn ⟨hp,ht⟩ (right_mem_Ioc.mpr pi_div_two_pos) ht).trans_eq ?_
  rw [show π/2/2 = π/4 by ring,tan_pi_div_four,show 1/(π/4) = 4/π by field_simp]
  field_simp
  ring

theorem j_sq_endpoint_lt : 4*log (4/π)/π^2 < 0.098 := by
  have he : 1.2733 ≤ exp 0.2417 := by apply exp_lower <;> norm_num [ePoly]
  have hb : 4/π < 1.2733 := (div_lt_iff₀ pi_pos).mpr (by linarith only [pi_gt_d4])
  have hl := (log_lt_iff_lt_exp (div_pos (by norm_num : 0 < (4:ℝ)) pi_pos)).mpr (hb.trans_le he)
  rw [div_lt_iff₀ (pow_pos pi_pos _)]
  linarith only [hl,pow_le_pow_left₀ (by norm_num : 0 ≤ (3.1415:ℝ)) pi_gt_d4.le 2]

theorem A_sq_endpoint_lt : 4/π^2 < 0.406 := by
  rw [div_lt_iff₀ (pow_pos pi_pos _)]
  linarith only [pow_le_pow_left₀ (by norm_num : 0 ≤ (3.14:ℝ)) pi_gt_d2.le 2]

theorem A_sq_lt (hp : 0 < t) (ht : t ≤ π/2) : (1 - t*cos t/sin t)/t^2 < 0.406 :=
  (A_sq_bounds hp ht).2.trans_lt A_sq_endpoint_lt

theorem ell_sq_lt (hp : 0 < t) (ht : t ≤ π/2) : log (t / sin t) / t^2 < 0.184 :=
  (ell_sq_bounds hp ht).2.trans_lt ell_sq_endpoint_lt

theorem j_sq_lt (hp : 0 < t) (ht : t ≤ π/2) : log (tan (t/2)/(t/2)) / t^2 < 0.098 :=
  (j_sq_bounds hp ht).2.trans_lt j_sq_endpoint_lt

end TetrationEnergy.Single.Fixed
