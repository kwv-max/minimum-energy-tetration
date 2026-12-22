import TetrationEnergy.Single.Fixed.FixedNumerics

/-! # The principal angle above the critical base

The logarithmic equation increases from −1 to infinity on (0, π).
The right-angle threshold cuts out the range of nonnegative real part
of the principal fixed point.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Set Filter Topology Real

theorem equation_limit_zero : Tendsto equation (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
  have hs : Tendsto (fun t : ℝ => sin t / t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [smul_eq_mul,zero_add,sin_zero,sub_zero,cos_zero,div_eq_mul_inv,mul_comm]
      using (hasDerivAt_sin 0).tendsto_slope_zero_right
  have hr : Tendsto (fun t : ℝ => t / sin t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_div,inv_one] using hs.inv₀ one_ne_zero
  have hc : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa only [cos_zero] using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  unfold equation
  simpa only [div_mul_eq_mul_div,log_one,one_mul,zero_sub]
    using (hr.log one_ne_zero).sub (hr.mul hc)

theorem equation_limit_pi : Tendsto equation (𝓝[<] π) atTop := by
  have hs : Tendsto sin (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sin_pi] using (continuous_sin.tendsto π).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT pi_pos] with t ht using sin_pos_of_mem_Ioo ht
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] π) (𝓝 π) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => t / sin t) (𝓝[<] π) atTop := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using ht.pos_mul_atTop pi_pos hs.inv_tendsto_nhdsGT_zero
  have hc := (continuous_cos.tendsto π).eventually_le_const
    (show cos π < 0 by rw [cos_pi]; norm_num)
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.comp hr)
  filter_upwards [Ioo_mem_nhdsLT pi_pos,hc.filter_mono nhdsWithin_le_nhds] with t ht hc
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ht.1.le hc) (sin_pos_of_mem_Ioo ht).le))

theorem equation_image : equation '' Ioo 0 π = Ioi (-1) := by
  refine Subset.antisymm ?_ (isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsGT pi_pos))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT pi_pos))
    (fun t ht => (equation_deriv ht).continuousAt.continuousWithinAt)
    equation_limit_zero equation_limit_pi)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨x,hx,hxt⟩ := exists_between ht.1
  have hx' : x ∈ Ioo 0 π := ⟨hx,hxt.trans ht.2⟩
  refine lt_of_le_of_lt (le_of_tendsto equation_limit_zero ?_) (equation_strict hx' ht hxt)
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact (equation_strict ⟨hy.1,hy.2.trans hx'.2⟩ hx' hy.2).le

variable {L t a : ℝ}

theorem root_of_equation (hL : 0 < L) (ht : t ∈ Ioo 0 π) (he : equation t = log L) :
    Root L t := by
  have hs := sin_pos_of_mem_Ioo ht
  have hh := congrArg exp (sub_eq_iff_eq_add.mp he)
  rw [exp_log (div_pos ht.1 hs),exp_add,exp_log hL] at hh
  exact ⟨hL,ht,sub_eq_zero.mpr ((div_eq_iff hs.ne').mp hh).symm⟩

theorem Root.supercritical (r : Root L t) : exp (-1) < L := by
  apply (lt_log_iff_exp_lt r.Lpos).mp
  rw [← r.eq_log]
  exact show equation t ∈ Ioi (-1) by
    rw [← equation_image]
    exact mem_image_of_mem equation r.angle

/-- Existence for all positive logarithmic bases above 1/e. -/
theorem root_supercritical (h : exp (-1) < L) : Root L (θ L) := by
  have hL := (exp_pos _).trans h
  have hm : log L ∈ equation '' Ioo 0 π := by
    rw [equation_image]
    exact (lt_log_iff_exp_lt hL).mpr h
  obtain ⟨t,ht,he⟩ := hm
  exact (root_of_equation hL ht he).canonical

theorem root_iff_supercritical : Root L (θ L) ↔ exp (-1) < L :=
  ⟨Root.supercritical,root_supercritical⟩

theorem root_log_iff (ha : 0 < a) :
    Root (log a) (θ (log a)) ↔ exp (1 / exp 1) < a := by
  rw [root_iff_supercritical,lt_log_iff_exp_lt ha,exp_neg,one_div]

theorem root_log_supercritical (ha : exp (1 / exp 1) < a) :
    Root (log a) (θ (log a)) :=
  (root_log_iff ((exp_pos _).trans ha)).mpr ha

theorem theta_strictMonoOn : StrictMonoOn θ (Ioi (exp (-1))) := by
  intro x hx y hy hxy
  have h := root_supercritical hx
  have h' := root_supercritical hy
  rw [← equation_strict.lt_iff_lt h.angle h'.angle,h.eq_log,h'.eq_log]
  exact log_lt_log h.Lpos hxy

theorem equation_half_pi : equation (π/2) = log (π/2) := by
  simp [equation]

theorem angle_le_half_pi_iff (h : Root L (θ L)) : θ L ≤ π/2 ↔ L ≤ π/2 := by
  have hm : π/2 ∈ Ioo (0 : ℝ) π := ⟨half_pos pi_pos,half_lt_self pi_pos⟩
  rw [← equation_strict.le_iff_le h.angle hm,h.eq_log,equation_half_pi,
    log_le_log_iff h.Lpos hm.1]

theorem angle_le_half_pi (h : Root L (θ L)) (hL : L ≤ π/2) : θ L ≤ π/2 :=
  (angle_le_half_pi_iff h).mpr hL

theorem angle_lt_half_pi_iff (h : Root L (θ L)) : θ L < π/2 ↔ L < π/2 := by
  have hm : π/2 ∈ Ioo (0 : ℝ) π := ⟨half_pos pi_pos,half_lt_self pi_pos⟩
  rw [← equation_strict.lt_iff_lt h.angle hm,h.eq_log,equation_half_pi,
    log_lt_log_iff h.Lpos hm.1]

theorem angle_eq_half_pi_iff (h : Root L (θ L)) : θ L = π/2 ↔ L = π/2 := by
  rw [eq_iff_le_not_lt,angle_le_half_pi_iff h,angle_lt_half_pi_iff h,eq_iff_le_not_lt]

theorem root_angle_log_iff (ha : 0 < a) :
    Root (log a) (θ (log a)) ∧ θ (log a) ≤ π/2 ↔ a ∈ Ioc (exp (1 / exp 1)) (exp (π/2)) := by
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨(root_log_iff ha).mp h,
      (log_le_iff_le_exp ha).mp ((angle_le_half_pi_iff h).mp ht)⟩
  · intro h
    have r := root_log_supercritical h.1
    exact ⟨r,angle_le_half_pi r ((log_le_iff_le_exp ha).mpr h.2)⟩

theorem Root.m_nonneg_iff (h : Root L (θ L)) : 0 ≤ m L ↔ L ≤ π/2 := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have he := strictAntiOn_cos.le_iff_ge
    ⟨pi_div_two_pos.le,(half_lt_self pi_pos).le⟩ (Ioo_subset_Icc_self h.angle)
  rw [cos_pi_div_two] at he
  rw [m,le_div_iff₀ h.sine,zero_mul,mul_nonneg_iff_of_pos_left hy]
  exact he.trans (angle_le_half_pi_iff h)

theorem Root.m_pos_iff (h : Root L (θ L)) : 0 < m L ↔ L < π/2 := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have he := strictAntiOn_cos.lt_iff_gt
    ⟨pi_div_two_pos.le,(half_lt_self pi_pos).le⟩ (Ioo_subset_Icc_self h.angle)
  rw [cos_pi_div_two] at he
  rw [m,lt_div_iff₀ h.sine,zero_mul,mul_pos_iff_of_pos_left hy]
  exact he.trans (angle_lt_half_pi_iff h)

end TetrationEnergy.Single.Fixed
