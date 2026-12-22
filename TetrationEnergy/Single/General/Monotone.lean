import TetrationEnergy.Single.Fixed.FixedGeometry
import TetrationEnergy.Single.Fixed.FixedCurvature

/-! Scalar comparisons along the principal branch. Each comparison
includes the right endpoint π/2. For the imaginary coordinate the
lower threshold 1 follows from the double-angle formula. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

variable {x y L : ℝ}

private theorem sine_Ioc (hx : x ∈ Ioc 0 (π/2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (half_lt_self pi_pos))

theorem ell_strict : StrictMonoOn (fun t => log (t / sin t)) (Ioc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact (continuousOn_id.div continuous_sin.continuousOn
      (fun _ ht => (sine_Ioc ht).ne')).log (fun _ ht => (div_pos ht.1 (sine_Ioc ht)).ne')
  rw [interior_Ioc]
  intro t ht
  have hs := sine_Ioc (Ioo_subset_Ioc_self ht)
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ht.1,ht.2⟩)
  have he := lt_tan ht.1 ht.2
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hc] at he
  have hd := ((hasDerivAt_id' t).fun_div (hasDerivAt_sin t) hs.ne').log (div_pos ht.1 hs).ne'
  rw [hd.deriv,one_mul]
  exact div_pos (div_pos (sub_pos.mpr he) (pow_pos hs _)) (div_pos ht.1 hs)

theorem ell_mono (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    log (x / sin x) ≤ log (y / sin y) :=
  ell_strict.monotoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans_le hxy,hy⟩ hxy

/-- The interior sign uses the sine-cube inequality from FixedCurvature.
At the right endpoint both denominators stay nonzero. -/
theorem curvature_strict : StrictMonoOn curvature (Ioc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact (continuousOn_const.div (continuous_sin.pow 2).continuousOn
      (fun _ ht => pow_ne_zero _ (sine_Ioc ht).ne')).sub
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun _ ht => pow_ne_zero _ ht.1.ne'))
  rw [interior_Ioc]
  intro t ht
  rw [(curvature_deriv ht).deriv]
  exact div_pos (mul_pos two_pos (sub_pos.mpr (sin_cubed ht)))
    (mul_pos (pow_pos ht.1 _) (pow_pos (sine_Ioc (Ioo_subset_Ioc_self ht)) _))

theorem curvature_mono (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    1 / sin x ^ 2 - 1 / x ^ 2 ≤ 1 / sin y ^ 2 - 1 / y ^ 2 :=
  curvature_strict.monotoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans_le hxy,hy⟩ hxy

theorem scaled_cot_deriv (hx : x ∈ Ioc 0 (π/2)) :
    HasDerivAt (fun t => t * cos t / sin t) ((sin x * cos x - x) / sin x ^ 2) x := by
  have hs := sine_Ioc hx
  refine (((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x)).fun_div
    (hasDerivAt_sin x) hs.ne').congr_deriv ?_
  field_simp
  linear_combination -x * (sin_sq_add_cos_sq x)

theorem scaled_cot_strict : StrictAntiOn (fun t => t * cos t / sin t) (Ioc 0 (π/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun _ ht => (scaled_cot_deriv ht).continuousAt.continuousWithinAt)
  intro t ht
  have hm := interior_subset ht
  have hs := sine_Ioc hm
  rw [(scaled_cot_deriv hm).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr
    ((mul_le_of_le_one_right hs.le (cos_le_one _)).trans_lt (sin_lt hm.1))) (pow_pos hs _)

theorem gmin_anti (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    (y/2) / tan (y/2) ≤ (x/2) / tan (x/2) := by
  have h : x/2 ≤ y/2 := div_le_div_of_nonneg_right hxy (by norm_num)
  have hy' := (half_lt_self (hx.trans_le hxy)).le.trans hy
  rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos,div_div_eq_mul_div,div_div_eq_mul_div]
  exact scaled_cot_strict.antitoneOn ⟨half_pos hx,h.trans hy'⟩
    ⟨half_pos (hx.trans_le hxy),hy'⟩ h

theorem m_anti (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    exp (y * cos y / sin y) * cos y ≤ exp (x * cos x / sin x) * cos x := by
  have h := scaled_cot_strict.antitoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans_le hxy,hy⟩ hxy
  exact mul_le_mul (exp_le_exp.mpr h)
    (cos_le_cos_of_nonneg_of_le_pi hx.le (hy.trans (half_lt_self pi_pos).le) hxy)
    (cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (hx.le.trans hxy),hy⟩)
    (exp_pos _).le

theorem Y_strict :
    StrictAntiOn (fun t => exp (t * cos t / sin t) * sin t) (Icc 1 (π/2)) := by
  have hd (t : ℝ) (ht : t ∈ Icc 1 (π/2)) :
      HasDerivAt (fun s => exp (s * cos s / sin s) * sin s)
        (exp (t * cos t / sin t) * ((sin (2*t) - t) / sin t)) t := by
    have hm : t ∈ Ioc 0 (π/2) := ⟨zero_lt_one.trans_le ht.1,ht.2⟩
    have hs := sine_Ioc hm
    refine ((scaled_cot_deriv hm).exp.fun_mul (hasDerivAt_sin t)).congr_deriv ?_
    rw [sin_two_mul]
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (div_neg_of_neg_of_pos
    (sub_neg.mpr (sin_le_one _ |>.trans_lt ht.1))
    (sine_Ioc ⟨zero_lt_one.trans ht.1, ht.2.le⟩))

theorem Y_anti (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2) :
    exp (y * cos y / sin y) * sin y ≤ exp (x * cos x / sin x) * sin x :=
  Y_strict.antitoneOn ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy

theorem Root.m_exp (r : Root L (θ L)) :
    m L = exp (θ L * cos (θ L) / sin (θ L)) * cos (θ L) := by
  simpa [P,Complex.exp_re,Complex.mul_re,Complex.mul_im,r.theta_eq,r.m_eq]
    using (congrArg Complex.re r.fixed).symm

theorem Root.Y_exp (r : Root L (θ L)) :
    Y L = exp (θ L * cos (θ L) / sin (θ L)) * sin (θ L) := by
  simpa [P,Complex.exp_im,Complex.mul_re,Complex.mul_im,r.theta_eq,r.m_eq]
    using (congrArg Complex.im r.fixed).symm

end TetrationEnergy.Single.Fixed
