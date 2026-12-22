import TetrationEnergy.Single.Fixed.Branch.FixedGAxis

/-! Uniform angular separation on the region used in the overlap proof.
The lower inequality follows from monotonicity of the argument of sinc.
The upper inequality uses the two coordinate directions successively. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Certificate
open Complex Gluing Set
open scoped ComplexConjugate
variable {L : ℝ} {z : ℂ}

private theorem G_axis_max_right (h : Certificate L)
    (hs : |z.im| ≤ 2.43) (ht : z.im < 0) (hr : 0 ≤ z.re) :
    (G L z).im ≤ (G L (z.im*I)).im := by
  let f := fun t : ℝ => (G L ((t : ℂ) + z.im*I)).im
  have hd (t : ℝ) (hu : 0 ≤ t) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    let w := (t : ℂ) + z.im*I
    have hi : w.im = z.im := by simp [w]
    have hc : Chart w := strip_chart (by rwa [hi])
    have he : HasDerivAt f (deriv (G L) w).im t :=
      along_real (h.G_analytic hc).differentiableAt.hasDerivAt
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv]
    exact h.G_deriv_im_nonpos hc (by rw [hi]; linarith only [(abs_le.mp hs).1,Real.pi_gt_three])
      (by rwa [hi]) (by simpa [w] using hu)
  have hm : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t hu => (hd t hu).1.continuousAt.continuousWithinAt)
      (fun t hu => (hd t (interior_subset hu)).1.differentiableWithinAt)
      (fun t hu => (hd t (interior_subset hu)).2)
  have hh := hm self_mem_Ici hr hr
  unfold f at hh
  rwa [ofReal_zero,zero_add,re_add_im] at hh

theorem G_axis_max (h : Certificate L) (hs : |z.im| ≤ 2.43) (ht : z.im < 0) :
    (G L z).im ≤ (G L (z.im*I)).im := by
  rcases le_total 0 z.re with hr|hr
  · exact h.G_axis_max_right hs ht hr
  · have hh := h.G_axis_max_right (z := -conj z) (by simpa using hs) (by simpa using ht) (by simpa using hr)
    rwa [G_odd,h.G_conj (strip_chart hs),neg_im,conj_im,neg_neg,neg_im,conj_im,neg_neg] at hh

theorem G_axis_monotone (h : Certificate L) :
    MonotoneOn (fun t : ℝ => (G L (t*I)).im) (Icc (-2.43) 2.43) := by
  let f := fun t : ℝ => (G L (t*I)).im
  have hd (t : ℝ) (ht : t ∈ Icc (-2.43) 2.43) :
      DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    have hs : |((t : ℂ)*I).im| ≤ 2.43 := by simpa using (abs_le.mpr ht)
    have hh : HasDerivAt (G L) (deriv (G L) (t*I)) (0 + (t : ℂ)*I) := by
      rw [zero_add]
      exact (h.G_analytic (strip_chart hs)).differentiableAt.hasDerivAt
    have he : HasDerivAt f (deriv (G L) (t*I)).re t := by
      simpa [f,mul_im] using along_im hh
    exact ⟨he.differentiableAt,by rw [he.deriv];linarith only [(h.G_wide hs).1]⟩
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)

theorem G_overlap_angles (h : Certificate L) (hz : z ∈ region)
    (hy : -Real.pi < z.im) (ht : z.im ≤ -1.77) :
    z.im + θ L ≤ (G L z).im + θ L ∧ (G L z).im + θ L < -0.03 := by
  have hn : z.im < 0 := by linarith only [ht]
  refine ⟨add_le_add_left (h.G_im_lower (region_chart hz) hy hn) _,?_⟩
  rcases hz with hs|hr
  · have he := h.G_axis_monotone (a := z.im) (b := -1.77) (abs_le.mp hs)
      (by norm_num) ht
    have hh : (G L z).im ≤ (G L axis).im := (h.G_axis_max hs hn).trans he
    linarith only [hh,h.G_axis,h.theta.2]
  · have hh := (im_le_norm _).trans_lt (h.G_ends hr).1
    rw [add_im,sub_im,ofReal_im] at hh
    linarith only [hh,ht,exp_end hr,h.theta.2]

end TetrationEnergy.Single.Fixed.Certificate
