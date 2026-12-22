import TetrationEnergy.Single.General.Phase
import TetrationEnergy.Single.General.AngleRoot

/-!
# The index on the principal branch

The angle parametrizes all logarithmic bases above the critical value.
Writing the index as a reciprocal reduces its strict decrease to the
increase of the logarithmic modulus divided by the angle.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Set Filter Topology Real

variable {t L : ℝ}

theorem theta_bijective : BijOn θ (Ioi (exp (-1))) (Ioo 0 π) := by
  refine ⟨fun _ hx => (root_supercritical hx).angle,theta_strictMonoOn.injOn,?_⟩
  intro t ht
  have hr := root_of_equation (exp_pos (equation t)) ht (log_exp _).symm
  exact ⟨_,hr.supercritical,hr.canonical.unique hr⟩

theorem theta_continuousOn : ContinuousOn θ (Ioi (exp (-1))) := by
  intro L hL
  have hm := isOpen_Ioo.mem_nhds (theta_bijective.mapsTo hL)
  exact (theta_strictMonoOn.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hL)
    (mem_of_superset hm theta_bijective.surjOn)).continuousWithinAt

private def slopeNumerator (t : ℝ) := 1 - t*cos t/sin t - log (t/sin t)

private theorem slopeNumerator_deriv (ht : t ∈ Ioo 0 π) :
    HasDerivAt slopeNumerator ((t^2 - sin t ^ 2)/(t * sin t ^ 2)) t := by
  have hp := ht.1
  have hs := sin_pos_of_mem_Ioo ht
  have ha := ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t)).fun_div
    (hasDerivAt_sin t) hs.ne'
  have hb := ((hasDerivAt_id' t).fun_div (hasDerivAt_sin t) hs.ne').log (div_pos hp hs).ne'
  refine ((ha.const_sub 1).fun_sub hb).congr_deriv ?_
  field_simp
  nlinarith only [congrArg (fun a : ℝ => t^2*a) (sin_sq_add_cos_sq t)]

private theorem slopeNumerator_zero :
    Tendsto slopeNumerator (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => sin t / t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [smul_eq_mul,zero_add,sin_zero,sub_zero,cos_zero,div_eq_mul_inv,mul_comm]
      using (hasDerivAt_sin 0).tendsto_slope_zero_right
  have hr : Tendsto (fun t : ℝ => t / sin t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_div,inv_one] using hs.inv₀ one_ne_zero
  have hc : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa only [cos_zero] using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  unfold slopeNumerator
  simpa only [div_mul_eq_mul_div,one_mul,sub_self,log_one] using
    ((hr.mul hc).const_sub 1).sub (hr.log one_ne_zero)

private theorem slopeNumerator_pos (ht : t ∈ Ioo 0 π) : 0 < slopeNumerator t := by
  have hm : StrictMonoOn slopeNumerator (Ioo 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hx =>
      (slopeNumerator_deriv hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    have hs := sin_pos_of_mem_Ioo hx'
    rw [(slopeNumerator_deriv hx').deriv]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (sin_lt hx'.1) hs.le (by decide)))
      (mul_pos hx'.1 (pow_pos hs _))
  obtain ⟨x,hx,hxt⟩ := exists_between ht.1
  have hx' : x ∈ Ioo 0 π := ⟨hx,hxt.trans ht.2⟩
  refine lt_of_le_of_lt (le_of_tendsto slopeNumerator_zero ?_) (hm hx' ht hxt)
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact (hm ⟨hy.1,hy.2.trans hx'.2⟩ hx' hy.2).le

private theorem ell_div_deriv (ht : t ∈ Ioo 0 π) :
    HasDerivAt (fun x : ℝ => log (x/sin x)/x) (slopeNumerator t / t^2) t := by
  have hp := ht.1
  have hs := sin_pos_of_mem_Ioo ht
  have hd := ((hasDerivAt_id' t).fun_div (hasDerivAt_sin t) hs.ne').log (div_pos hp hs).ne'
  refine (hd.fun_div (hasDerivAt_id' t) hp.ne').congr_deriv ?_
  unfold slopeNumerator
  field_simp

theorem ell_div_strictMonoOn : StrictMonoOn (fun t => log (t/sin t)/t) (Ioo 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht =>
    (ell_div_deriv ht).continuousAt.continuousWithinAt)
  intro t ht
  have ht' := interior_subset ht
  rw [(ell_div_deriv ht').deriv]
  exact div_pos (slopeNumerator_pos ht') (pow_pos ht'.1 _)

private theorem ell_div_pos (ht : t ∈ Ioo 0 π) : 0 < log (t/sin t)/t :=
  div_pos (log_pos ((one_lt_div (sin_pos_of_mem_Ioo ht)).mpr (sin_lt ht.1))) ht.1

private def indexDen (t : ℝ) := t * (1 + (log (t/sin t)/t)^2)

private theorem indexDen_pos (ht : t ∈ Ioo 0 π) : 0 < indexDen t :=
  mul_pos ht.1 (by positivity)

private theorem indexDen_mono : StrictMonoOn indexDen (Ioo 0 π) := by
  intro a ha b hb hab
  have hh := pow_le_pow_left₀ (ell_div_pos ha).le (ell_div_strictMonoOn ha hb hab).le 2
  unfold indexDen
  exact (mul_lt_mul_of_pos_right hab (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hb.1.le)

private theorem indexDen_continuous : ContinuousOn indexDen (Ioo 0 π) :=
  continuousOn_id.mul (continuousOn_const.add
    ((show ContinuousOn (fun t => log (t/sin t)/t) (Ioo 0 π) from
      fun _ ht => (ell_div_deriv ht).continuousAt.continuousWithinAt).pow 2))

private theorem nu_formula (h : Root L (θ L)) : ν L = 2*π / indexDen (θ L) := by
  have ht := h.angle.1
  have he : indexDen (θ L) = (θ L ^ 2 + ℓ L ^ 2)/θ L := by
    unfold indexDen ℓ
    field_simp
  rw [nu_eq,he,div_div_eq_mul_div,add_comm (ℓ L ^ 2)]

theorem nu_strictAntiOn : StrictAntiOn ν (Ioi (exp (-1))) := by
  intro x hx y hy hxy
  have h := root_supercritical hx
  have h' := root_supercritical hy
  rw [nu_formula h,nu_formula h']
  exact div_lt_div_of_pos_left two_pi_pos (indexDen_pos h.angle)
    (indexDen_mono h.angle h'.angle (theta_strictMonoOn hx hy hxy))

theorem nu_continuousOn : ContinuousOn ν (Ioi (exp (-1))) := by
  have hc := indexDen_continuous.comp theta_continuousOn theta_bijective.mapsTo
  exact (continuousOn_const.div hc (fun _ hx => (indexDen_pos (theta_bijective.mapsTo hx)).ne'))
    |>.congr fun _ hx => nu_formula (root_supercritical hx)

private theorem indexDen_zero : Tendsto indexDen (𝓝[>] 0) (𝓝 0) := by
  have hp : π/2 ∈ Ioo (0:ℝ) π := ⟨pi_div_two_pos,half_lt_self pi_pos⟩
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb := ht.mul_const (1 + (log ((π/2)/sin (π/2))/(π/2))^2)
  rw [zero_mul] at hb
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht using (indexDen_pos ht).le
  filter_upwards [Ioo_mem_nhdsGT hp.1] with t ht
  have ht' : t ∈ Ioo 0 π := ⟨ht.1,ht.2.trans hp.2⟩
  have h := (ell_div_strictMonoOn ht' hp ht.2).le
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (ell_div_pos ht').le h 2)) ht.1.le

private theorem indexDen_pi : Tendsto indexDen (𝓝[<] π) atTop := by
  have hs : Tendsto sin (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sin_pi] using (continuous_sin.tendsto π).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT pi_pos] with t ht using sin_pos_of_mem_Ioo ht
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] π) (𝓝 π) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => t/sin t) (𝓝[<] π) atTop := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using ht.pos_mul_atTop pi_pos hs.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.comp hr)
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with t ht
  calc
    log (t/sin t) = t * (log (t/sin t)/t) := (mul_div_cancel₀ _ ht.1.ne').symm
    _ ≤ indexDen t := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (log (t/sin t)/t - 1/2)]) ht.1.le

theorem nu_bijective : BijOn ν (Ioi (exp (-1))) (Ioi 0) := by
  refine ⟨?_,nu_strictAntiOn.injOn,?_⟩
  · intro L hL
    have h := root_supercritical hL
    rw [nu_formula h]
    exact div_pos two_pi_pos (indexDen_pos h.angle)
  have hd : Ioi 0 ⊆ indexDen '' Ioo 0 π :=
    isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioo_mem_nhdsGT pi_pos))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT pi_pos))
      indexDen_continuous indexDen_zero indexDen_pi
  intro x hx
  obtain ⟨t,ht,he⟩ := hd (show 2*π/x ∈ Ioi 0 from div_pos two_pi_pos hx)
  obtain ⟨L,hL,hθ⟩ := theta_bijective.surjOn ht
  refine ⟨L,hL,?_⟩
  rw [nu_formula (root_supercritical hL),hθ,he,div_div_cancel₀ two_pi_pos.ne']

end TetrationEnergy.Single.Fixed
