import TetrationEnergy.Single.Contour.ContourCauchy

/-!
# Uniform Taylor enclosures of the middle-line inverse

For t above 3 the additional slope estimate bounds the height by
4 a t through t = 5. This keeps the same loss in the cosine estimate
as the quadratic bound on the shorter segment 0 ≤ t ≤ 4.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real
open Complex (I)
variable {χ f : ℂ → ℂ} {d a b t : ℝ}

structure AxisBounds (χ : ℂ → ℂ) (d a b : ℝ) : Prop where
  analytic : ∀ t, AnalyticAt ℂ χ (axis t)
  center : χ (axis 0) = π*I
  slope : deriv χ (axis 0) = d
  width : ∀ t ∈ Ioc (0:ℝ) 5, -(χ (axis t)).re ∈ Ioc 0 (d*t + b*t^3)
  height : ∀ t ∈ Ioc (0:ℝ) 5, 0 < (χ (axis t)).im-π ∧
    (χ (axis t)).im-π ≤ a*t^2 ∧ (χ (axis t)).im-π ≤ 4*a*t

private theorem fence {f f' g g' : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (h₀ : f s ≤ g s) (hd : ∀ t, 0 ≤ t → f' t ≤ g' t) (hs : 0 ≤ s) (ht : s ≤ t) :
    f t ≤ g t :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun r _ => (hf r).continuousAt.continuousWithinAt) (fun r _ => (hf r).hasDerivWithinAt)
    h₀ (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => (hg r).hasDerivWithinAt)
    (fun r hr => hd r (hs.trans hr.1)) (right_mem_Icc.mpr ht)

theorem axis_im_deriv (hf : AnalyticAt ℂ f (axis t)) :
    HasDerivAt (fun r => (f (axis r)).im) (-(deriv f (axis t)).im) t := by
  rw [← Complex.neg_im]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (axis_comp hf)

theorem axis_re_deriv (hf : AnalyticAt ℂ f (axis t)) :
    HasDerivAt (fun r => (f (axis r)).re) (-(deriv f (axis t)).re) t := by
  rw [← Complex.neg_re]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (axis_comp hf)

private theorem height_quad (ha : ∀ t, AnalyticAt ℂ χ (axis t))
    (hc : χ (axis 0) = π*I) (hs : deriv χ (axis 0) = d)
    (h₂ : ∀ t, ‖deriv (deriv χ) (axis t)‖ ≤ 2*a) (ht : 0 ≤ t) :
    (χ (axis t)).im - π ≤ a*t^2 := by
  have h₁ (r : ℝ) (hr : 0 ≤ r) : -(deriv χ (axis r)).im ≤ 2*a*r := by
    refine fence (f := fun u => -(deriv χ (axis u)).im)
      (f' := fun u => -(-(deriv (deriv χ) (axis u)).im))
      (g := fun u => 2*a*u) (g' := fun _ => 2*a)
      (fun u => (axis_im_deriv (ha u).deriv).neg)
      (fun u => by simpa using (hasDerivAt_id' u).const_mul (2*a))
      (by simp [hs]) ?_ le_rfl hr
    intro u _
    rw [neg_neg]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h₂ u))
  refine fence (f := fun u => (χ (axis u)).im-π) (g := fun u => a*u^2)
    (f' := fun u => -(deriv χ (axis u)).im) (g' := fun u => 2*a*u)
    (fun u => (axis_im_deriv (ha u)).sub_const _) ?_ (by simp [hc]) h₁ le_rfl ht
  intro u
  exact (((hasDerivAt_id' u).pow 2).const_mul a).congr_deriv (by norm_num; ring)

private theorem width_cubic (ha : ∀ t, AnalyticAt ℂ χ (axis t))
    (hc : χ (axis 0) = π*I) (hs : deriv χ (axis 0) = d)
    (hz : (deriv (deriv χ) (axis 0)).re = 0)
    (h₃ : ∀ t, ‖deriv (deriv (deriv χ)) (axis t)‖ ≤ 6*b) (ht : 0 ≤ t) :
    -(χ (axis t)).re ≤ d*t + b*t^3 := by
  have h₂ (r : ℝ) (hr : 0 ≤ r) : -(deriv (deriv χ) (axis r)).re ≤ 6*b*r := by
    refine fence (f := fun u => -(deriv (deriv χ) (axis u)).re)
      (f' := fun u => -(-(deriv (deriv (deriv χ)) (axis u)).re))
      (g := fun u => 6*b*u) (g' := fun _ => 6*b)
      (fun u => (axis_re_deriv (ha u).deriv.deriv).neg)
      (fun u => by simpa using (hasDerivAt_id' u).const_mul (6*b))
      (by simp [hz]) ?_ le_rfl hr
    intro u _
    rw [neg_neg]
    exact (Complex.re_le_norm _).trans (h₃ u)
  have h₁ (r : ℝ) (hr : 0 ≤ r) : (deriv χ (axis r)).re ≤ d + 3*b*r^2 := by
    refine fence (f := fun u => (deriv χ (axis u)).re)
      (f' := fun u => -(deriv (deriv χ) (axis u)).re)
      (g := fun u => d + 3*b*u^2) (g' := fun u => 6*b*u)
      (fun u => axis_re_deriv (ha u).deriv) ?_ (by simp [hs]) h₂ le_rfl hr
    intro u
    exact ((((hasDerivAt_id' u).pow 2).const_mul (3*b)).const_add d).congr_deriv
      (by norm_num; ring)
  refine fence (f := fun u => -(χ (axis u)).re)
    (f' := fun u => -(-(deriv χ (axis u)).re)) (g := fun u => d*u+b*u^3)
    (g' := fun u => d+3*b*u^2) (fun u => (axis_re_deriv (ha u)).neg) ?_
    (by simp [hc]) (fun u hu => by rw [neg_neg]; exact h₁ u hu) le_rfl ht
  intro u
  exact (((hasDerivAt_id' u).const_mul d).fun_add
    (((hasDerivAt_id' u).pow 3).const_mul b)).congr_deriv (by norm_num; ring)

theorem AxisBounds.of_derivs (ha : ∀ t, AnalyticAt ℂ χ (axis t))
    (hc : χ (axis 0) = π*I) (hs : deriv χ (axis 0) = d)
    (hz : (deriv (deriv χ) (axis 0)).re = 0)
    (hw : ∀ t, 0 < t → (χ (axis t)).re < 0)
    (hr : ∀ t, 0 < t → π < (χ (axis t)).im)
    (hi : ∀ t, |(deriv χ (axis t)).im| ≤ 5.5*a)
    (h₂ : ∀ t, ‖deriv (deriv χ) (axis t)‖ ≤ 2*a)
    (h₃ : ∀ t, ‖deriv (deriv (deriv χ)) (axis t)‖ ≤ 6*b) :
    AxisBounds χ d a b := by
  refine ⟨ha,hc,hs,fun t ht => ⟨neg_pos.mpr (hw t ht.1),
    width_cubic ha hc hs hz h₃ ht.1.le⟩,?_⟩
  intro t ht
  have hq := height_quad ha hc hs h₂ ht.1.le
  have hp : 0 ≤ a := by linarith only [(norm_nonneg _).trans (h₂ t)]
  refine ⟨sub_pos.mpr (hr t ht.1),hq,?_⟩
  rcases le_total t 3 with ht'|ht'
  · linarith only [hq,mul_le_mul_of_nonneg_left ht' (mul_nonneg hp ht.1.le),
      mul_nonneg hp ht.1.le]
  have hl : (χ (axis t)).im - π ≤ a*3^2 + (5.5*a)*(t-3) := by
    refine fence (f := fun u => (χ (axis u)).im-π) (f' := fun u => -(deriv χ (axis u)).im)
      (g := fun u => a*3^2 + (5.5*a)*(u-3)) (g' := fun _ => 5.5*a)
      (fun u => (axis_im_deriv (ha u)).sub_const _) ?_
      (by simpa using height_quad ha hc hs h₂ (t := 3) (by norm_num))
      (fun u _ => (neg_le_abs _).trans (hi u)) (by norm_num) ht'
    intro u
    simpa using (((hasDerivAt_id' u).sub_const 3).const_mul (5.5*a)).const_add (a*3^2)
  linarith only [hl,mul_le_mul_of_nonneg_left ht.2 hp]

end TetrationEnergy.Single.Contour
