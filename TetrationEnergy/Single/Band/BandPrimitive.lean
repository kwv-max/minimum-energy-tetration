import TetrationEnergy.Single.Welding.WeldStrips

/-! Boundary differentiability for the fiber primitive. Horizontal
increments at the given height and then vertical increments are exact
line integrals, even when the first point is on an edge. This yields a
full derivative at the edge without assuming analyticity across it. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Metric MeasureTheory Weld Weld.Primitive
open scoped Real

variable {b : Weld.Box} {u : Cb} {F : ℂ → ℂ} {e : ℝ} {z w : ℂ}

private theorem foot_estimate (hu : mapsBox b u) (z w : ℂ) :
    b.a * |foot u w - foot u z| ≤ ‖w-z‖ := by
  have hr (t : ℂ) : (path u (foot u t)).re = t.re := (path_seam hu).parameter_spec _
  rcases le_total (foot u z) (foot u w) with h|h
  · have hp := path_lower hu h
    rw [sub_re,hr,hr] at hp
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hp.trans (re_le_norm (w-z))
  · have hp := path_lower hu h
    rw [sub_re,hr,hr] at hp
    rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,norm_sub_rev]
    exact hp.trans (re_le_norm (z-w))

private def cost (b : Weld.Box) : ℝ := 1 + 2*b.M/b.a

private theorem cost_pos (b : Weld.Box) : 0 < cost b :=
  add_pos zero_lt_one (div_pos (mul_pos zero_lt_two b.max_pos) b.pos)

private theorem cost_estimate (hu : mapsBox b u) (he : |e| = 1) (z w : ℂ) :
    b.M * |foot u w - foot u z| + |e*depth u w - e*depth u z| ≤ cost b * ‖w-z‖ := by
  have hm : ‖path u (foot u w) - path u (foot u z)‖ ≤ b.M * |foot u w - foot u z| := by
    rw [path_sub]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hu.norm_exp_le t
  have hi := (abs_im_le_norm _).trans hm
  have hz := abs_im_le_norm (w-z)
  rw [sub_im] at hi hz
  have hv : |depth u w - depth u z| ≤ b.M * |foot u w - foot u z| + ‖w-z‖ := by
    rw [depth,depth,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hi hz)
  have ha := (le_div_iff₀ b.pos).mpr
    (by rw [mul_comm];exact foot_estimate hu z w :
      |foot u w - foot u z| * b.a ≤ ‖w-z‖)
  rw [← mul_sub,abs_mul,he,one_mul,cost,add_mul,div_mul_eq_mul_div,mul_assoc (2 : ℝ),mul_div_assoc,mul_div_assoc]
  linarith only [hv,mul_le_mul_of_nonneg_left ha b.max_pos.le]

private theorem primitive_error (hu : mapsBox b u) (he : |e| = 1)
    (hc : Continuous F) (hd : DifferentiableOn ℂ F (domain u e))
    (h₀ : ∀ t, F (path u t) = exp (-u t)) (z₀ d : ℂ) {x y r s ε : ℝ}
    (hr : r ∈ Icc 0 (2*π)) (hε : 0 < ε)
    (hb : ∀ t ∈ uIcc x y, ∀ v ∈ uIcc r s, ‖F (spot u e t v) - d‖ ≤ ε) :
    ‖primitive u e F z₀ (spot u e y s) - primitive u e F z₀ (spot u e x r) -
      (spot u e y s - spot u e x r)*d‖ ≤ ε*(b.M*|y-x| + |s-r|) := by
  have h₁ : (∫ t in x..y, d*exp (u t)) = d*spot u e y r - d*spot u e x r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => d*spot u e t r)
      (fun t _ => (spot_horizontal u e t r).const_mul d)
      ((show Continuous (fun t => d*exp (u t)) from continuous_const.mul u.continuous.cexp).intervalIntegrable _ _)
  have h₂ : (∫ _ in r..s, d*direction e) = d*spot u e y s - d*spot u e y r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => d*spot u e y t)
      (fun t _ => (spot_vertical u e y t).const_mul d)
      (continuous_const.intervalIntegrable _ _)
  have hx : ‖(primitive u e F z₀ (spot u e y r) - primitive u e F z₀ (spot u e x r)) -
      (d*spot u e y r - d*spot u e x r)‖ ≤ ε*b.M*|y-x| := by
    rw [primitive_across hu he hc hd h₀ z₀ _ _ hr,← h₁,← intervalIntegral.integral_sub
      (((across_continuous u e hc).uncurry_right r).intervalIntegrable _ _)
      ((show Continuous (fun t => d*exp (u t)) from continuous_const.mul u.continuous.cexp).intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [across,← sub_mul,norm_mul]
    exact mul_le_mul (hb t (uIoc_subset_uIcc ht) r left_mem_uIcc) (hu.norm_exp_le t) (norm_nonneg _) hε.le
  have hy : ‖(primitive u e F z₀ (spot u e y s) - primitive u e F z₀ (spot u e y r)) -
      (d*spot u e y s - d*spot u e y r)‖ ≤ ε*|s-r| := by
    rw [primitive_along hu he hc,← h₂,← intervalIntegral.integral_sub
      (((along_continuous u e hc).uncurry_left y).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [along,← sub_mul,norm_mul,direction,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,
      he,norm_I,one_mul,mul_one]
    exact hb y right_mem_uIcc v (uIoc_subset_uIcc hv)
  have hh := (norm_add_le _ _).trans (add_le_add hx hy)
  rw [show primitive u e F z₀ (spot u e y s) - primitive u e F z₀ (spot u e x r) -
      (spot u e y s-spot u e x r)*d =
        ((primitive u e F z₀ (spot u e y r) - primitive u e F z₀ (spot u e x r)) -
          (d*spot u e y r - d*spot u e x r)) +
        ((primitive u e F z₀ (spot u e y s) - primitive u e F z₀ (spot u e y r)) -
          (d*spot u e y s - d*spot u e y r)) by ring]
  exact hh.trans_eq (by ring)

theorem primitive_closed_deriv (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ t, F (path u t) = exp (-u t))
    (z₀ : ℂ) (hz : e*depth u z ∈ Icc 0 (2*π)) :
    HasDerivAt (primitive u e F z₀) (F z) z := by
  let p (w : ℂ) := (foot u w,e*depth u w)
  have hp : Continuous p := (foot_cont hu).prodMk (continuous_const.mul (depth_cont hu))
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hv := div_pos hε (cost_pos b)
  have hn : ∀ᶠ q in 𝓝 (p z), F ((spot u e).uncurry q) ∈ ball (F z) (ε/cost b) := by
    apply (hc.comp (spot_continuous u e)).continuousAt.eventually
    change ball (F z) (ε/cost b) ∈ 𝓝 (F (spot u e (foot u z) (e*depth u z)))
    rw [spot_recover hu he]
    exact ball_mem_nhds _ hv
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hn
  filter_upwards [hp.continuousAt.eventually (ball_mem_nhds (p z) hδ)] with w hw
  have hh : dist (p z).1 (p w).1 < δ ∧ dist (p z).2 (p w).2 < δ := by
    rw [dist_comm,Prod.dist_eq,max_lt_iff] at hw
    exact hw
  have hb : ∀ t ∈ uIcc (foot u z) (foot u w), ∀ v ∈ uIcc (e*depth u z) (e*depth u w),
      ‖F (spot u e t v)-F z‖ ≤ ε/cost b := by
    intro t ht v hv'
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hδ' (y := (t,v))
    rw [dist_comm,Prod.dist_eq]
    exact max_lt ((Real.dist_left_le_of_mem_uIcc ht).trans_lt hh.1)
      ((Real.dist_left_le_of_mem_uIcc hv').trans_lt hh.2)
  have ha := primitive_error hu he hc hd h₀ z₀ (F z) hz hv hb
  rw [spot_recover hu he,spot_recover hu he] at ha
  refine ha.trans ?_
  exact (mul_le_mul_of_nonneg_left (cost_estimate hu he z w) hv.le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ (cost_pos b).ne'])

end TetrationEnergy.Single.Band
