import TetrationEnergy.Single.Contour.ContourPoleChart

/-!
# The pole segment from the analytic lift χ

Twice integrating the second derivative and three times integrating the
third derivative gives the two Taylor bounds with their exact factorials.
Only values and derivatives along −t + iπ, 0 ≤ t ≤ 5, are used.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real
open Complex (I)
variable {χ : ℂ → ℂ} {d t : ℝ}

def axis (t : ℝ) : ℂ := -(t:ℂ) + π*I

/-- Derivative certificate on the central horizontal line in §7. -/
structure PoleLift (d : ℝ) (χ : ℂ → ℂ) : Prop where
  analytic : ∀ t ∈ Icc (0:ℝ) 5, AnalyticAt ℂ χ (axis t)
  center : χ (axis 0) = π*I
  slope : deriv χ (axis 0) = d
  skew : (deriv (deriv χ) (axis 0)).re = 0
  second : ∀ t ∈ Icc (0:ℝ) 5, ‖deriv (deriv χ) (axis t)‖ ≤ 0.05
  third : ∀ t ∈ Icc (0:ℝ) 5, ‖deriv (deriv (deriv χ)) (axis t)‖ ≤ 0.03

theorem axis_deriv (t : ℝ) : HasDerivAt axis (-1) t := by
  simpa only [Complex.ofReal_one,Pi.neg_apply] using! ((hasDerivAt_id' t).ofReal_comp.neg.add_const ((π:ℂ)*I))

theorem axis_comp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (axis t)) :
    HasDerivAt (fun u => f (axis u)) (-deriv f (axis t)) t := by
  simpa only [Function.comp_def,mul_neg_one] using
    hf.differentiableAt.hasDerivAt.comp t (axis_deriv t)

private theorem comparison {f f' : ℝ → ℂ} {b b' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 5, HasDerivAt f (f' t) t)
    (hz : f 0 = 0) (hb : ∀ t, HasDerivAt b (b' t) t) (hb₀ : b 0 = 0)
    (h : ∀ t ∈ Icc (0:ℝ) 5, ‖f' t‖ ≤ b' t) (ht : t ∈ Icc (0:ℝ) 5) :
    ‖f t‖ ≤ b t := by
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by rw [hz,hb₀,norm_zero]) hb (fun u hu => h u (Ico_subset_Icc_self hu)) ht

private theorem slope_error {f : ℂ → ℂ} {a : ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 5, AnalyticAt ℂ f (axis t))
    (ha : ∀ t ∈ Icc (0:ℝ) 5, ‖deriv f (axis t)‖ ≤ a) (ht : t ∈ Icc (0:ℝ) 5) :
    ‖f (axis t) - f (axis 0)‖ ≤ a*t := by
  refine comparison (f := fun u => f (axis u) - f (axis 0))
    (f' := fun u => -deriv f (axis u)) (b := fun u => a*u) (b' := fun _ => a)
    (fun u hu => (axis_comp (hf u hu)).sub_const _) (sub_self _)
    (fun u => by simpa using (hasDerivAt_id' u).const_mul a) (mul_zero _) ?_ ht
  intro u hu
  rw [norm_neg]
  exact ha u hu

theorem PoleLift.quadratic (h : PoleLift d χ) (ht : t ∈ Icc (0:ℝ) 5) :
    ‖χ (axis t) - π*I + (t:ℂ)*d‖ ≤ 0.025*t^2 := by
  refine comparison (f := fun u => χ (axis u) - π*I + (u:ℂ)*d)
    (f' := fun u => -deriv χ (axis u) + d) (b := fun u => 0.025*u^2)
    (b' := fun u => 0.05*u) ?_ (by simp [h.center]) ?_ (by norm_num) ?_ ht
  · intro u hu
    simpa using ((axis_comp (h.analytic u hu)).sub_const ((π:ℂ)*I)).fun_add
      ((hasDerivAt_id' u).ofReal_comp.mul_const (d:ℂ))
  · intro u
    refine (((hasDerivAt_id' u).pow 2).const_mul 0.025).congr_deriv ?_
    norm_num
    ring
  · intro u hu
    rw [← h.slope, neg_add_eq_sub,norm_sub_rev]
    exact slope_error (f := deriv χ) (fun v hv => (h.analytic v hv).deriv) h.second hu

private theorem PoleLift.slope_quadratic (h : PoleLift d χ) (ht : t ∈ Icc (0:ℝ) 5) :
    ‖-deriv χ (axis t) + d - t * deriv (deriv χ) (axis 0)‖ ≤ 0.015*t^2 := by
  refine comparison (f := fun u => -deriv χ (axis u) + d - u * deriv (deriv χ) (axis 0))
    (f' := fun u => deriv (deriv χ) (axis u) - deriv (deriv χ) (axis 0))
    (b := fun u => 0.015*u^2) (b' := fun u => 0.03*u) ?_ (by simp [h.slope]) ?_
    (by norm_num) ?_ ht
  · intro u hu
    simpa using ((axis_comp (h.analytic u hu).deriv).neg.add_const (d:ℂ)).fun_sub
      ((hasDerivAt_id' u).ofReal_comp.mul_const (deriv (deriv χ) (axis 0)))
  · intro u
    refine (((hasDerivAt_id' u).pow 2).const_mul 0.015).congr_deriv ?_
    norm_num
    ring
  · exact fun _ hu => slope_error (f := deriv (deriv χ))
      (fun v hv => (h.analytic v hv).deriv.deriv) h.third hu

theorem PoleLift.cubic (h : PoleLift d χ) (ht : t ∈ Icc (0:ℝ) 5) :
    ‖χ (axis t) - π*I + (t:ℂ)*d - ((t^2/2 : ℝ):ℂ) * deriv (deriv χ) (axis 0)‖ ≤
      0.005*t^3 := by
  refine comparison (f := fun u => χ (axis u) - π*I + (u:ℂ)*d -
    ((u^2/2:ℝ):ℂ)*deriv (deriv χ) (axis 0))
    (f' := fun u => -deriv χ (axis u) + d - u * deriv (deriv χ) (axis 0))
    (b := fun u => 0.005*u^3) (b' := fun u => 0.015*u^2) ?_ (by simp [h.center]) ?_
    (by norm_num) (fun _ hu => h.slope_quadratic hu) ht
  · intro u hu
    have hd : HasDerivAt (fun r : ℝ => r^2/2) u u := by
      exact (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv (by norm_num)
    simpa only [Complex.ofReal_one,one_mul] using
      (((axis_comp (h.analytic u hu)).sub_const ((π:ℂ)*I)).fun_add
        ((hasDerivAt_id' u).ofReal_comp.mul_const (d:ℂ))).fun_sub
        (hd.ofReal_comp.mul_const (deriv (deriv χ) (axis 0)))
  · intro u
    refine (((hasDerivAt_id' u).pow 3).const_mul 0.005).congr_deriv ?_
    norm_num
    ring

theorem PoleLift.height (h : PoleLift d χ) (ht : t ∈ Icc (0:ℝ) 5) :
    |(χ (axis t)).im - π| ≤ 0.025*t^2 := by
  simpa using (Complex.abs_im_le_norm _).trans (h.quadratic ht)

theorem PoleLift.width (h : PoleLift d χ) (hd : 1 ≤ d) (ht : t ∈ Ioc (0:ℝ) 5) :
    -(χ (axis t)).re ∈ Ioc 0 (upperX d t) := by
  have hq := (Complex.re_le_norm _).trans (h.quadratic (Ioc_subset_Icc_self ht))
  have hc := (Complex.abs_re_le_norm _).trans (h.cubic (Ioc_subset_Icc_self ht))
  simp only [Complex.sub_re,Complex.add_re,Complex.I_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,h.skew,zero_mul,mul_zero,sub_zero] at hq hc
  constructor
  · linarith only [hq,ht.1,mul_le_mul_of_nonneg_left ht.2 ht.1.le,
      mul_le_mul_of_nonneg_left hd ht.1.le]
  · unfold upperX
    linarith only [(abs_le.mp hc).1]

end TetrationEnergy.Single.Contour
