import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cancellation of the pole in the hyperbolic distance

The function 1/sinh² x − 1/x² is increasing from −1/3. The lower
bound and monotonicity are proved directly by derivative estimates,
without an asymptotic expansion near zero.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real
variable {x t d : ℝ}

private theorem nonneg_aux {f : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → ∃ a, HasDerivAt f a x ∧ 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun r hr => (hd r hr).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (interior_subset hr : r ∈ Ici 0)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨a,ha,h⟩ := hd r (interior_subset hr : r ∈ Ici 0)
      rwa [ha.deriv]
  simpa only [hz] using hm self_mem_Ici hx hx

theorem sinh_le_mul_cosh (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  rw [← sub_nonneg]
  apply nonneg_aux (f := fun r => r * cosh r - sinh r) (by simp) _ hx
  intro r hr
  refine ⟨_, ((hasDerivAt_id' r).fun_mul (hasDerivAt_cosh r)).fun_sub (hasDerivAt_sinh r),?_⟩
  linarith only [mul_nonneg hr (sinh_nonneg_iff.mpr hr)]

private theorem cosh_lower (hx : 0 ≤ x) : 1+x^2/2 ≤ cosh x := by
  rw [← sub_nonneg]
  apply nonneg_aux (f := fun r => cosh r - (1+r^2/2)) (by simp) _ hx
  intro r hr
  refine ⟨_, (hasDerivAt_cosh r).fun_sub
    ((((hasDerivAt_id' r).pow 2).div_const 2).const_add 1), ?_⟩
  norm_num
  exact hr

private theorem sinh_lower (hx : 0 ≤ x) : x+x^3/6 ≤ sinh x := by
  rw [← sub_nonneg]
  apply nonneg_aux (f := fun r => sinh r - (r+r^3/6)) (by simp) _ hx
  intro r hr
  refine ⟨_, (hasDerivAt_sinh r).fun_sub
    ((hasDerivAt_id' r).fun_add (((hasDerivAt_id' r).pow 3).div_const 6)), ?_⟩
  norm_num
  linarith only [cosh_lower hr]

theorem sinh_cube_lower (hx : 0 ≤ x) : x^3 * cosh x ≤ sinh x ^ 3 := by
  rw [← sub_nonneg]
  apply nonneg_aux (f := fun r => sinh r ^ 3 - r^3 * cosh r) (by simp) _ hx
  intro r hr
  refine ⟨_, ((hasDerivAt_sinh r).pow 3).fun_sub
    (((hasDerivAt_id' r).pow 3).fun_mul (hasDerivAt_cosh r)),?_⟩
  have hs : r^2 + r^4/3 ≤ sinh r ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) (sinh_lower hr) 2, sq_nonneg (r^3)]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hs (cosh_pos r).le,
    mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hr) (show 0 ≤ r^3 by positivity)]

/-- Subtract the leading double pole. -/
def sinhError (x : ℝ) := 1/sinh x^2 - 1/x^2

theorem sinhError_mono : MonotoneOn sinhError (Ioi 0) := by
  have hd : ∀ r : ℝ, 0 < r → HasDerivAt sinhError
      (2*(sinh r^3 - r^3*cosh r)/(r^3*sinh r^3)) r := by
    intro r hr
    have hs := sinh_pos_iff.mpr hr
    have h := ((hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_sinh r).pow 2)
      (pow_ne_zero _ hs.ne')).fun_sub ((hasDerivAt_const r (1:ℝ)).fun_div
      ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ hr.ne'))
    refine h.congr_deriv ?_
    norm_num
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
  · exact fun r hr => (hd r (interior_subset hr : r ∈ Ioi 0)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro r hr
    have hp : 0 < r := hr
    have hs := sinh_pos_iff.mpr hp
    rw [(hd r hp).deriv]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (sinh_cube_lower hp.le)))
      (by positivity)

private theorem error_slope (hx : 0 ≤ x) :
    0 ≤ (x^2-3)*sinh x*cosh x + x*sinh x^2 + 3*x := by
  apply nonneg_aux (f := fun r => (r^2-3)*sinh r*cosh r + r*sinh r^2 + 3*r) (by simp) _ hx
  intro r hr
  have h := hasDerivAt_id' r
  have h₁ := hasDerivAt_sinh r
  have h₂ := hasDerivAt_cosh r
  refine ⟨_, ((((((h.pow 2).sub_const 3).fun_mul h₁).fun_mul h₂).fun_add
    (h.fun_mul (h₁.pow 2))).fun_add (h.const_mul 3)),?_⟩
  have hs := sinh_nonneg_iff.mpr hr
  have ht := sinh_le_mul_cosh hr
  norm_num
  linarith only [mul_le_mul_of_nonneg_right ht hs, pow_le_pow_left₀ hs ht 2,
    cosh_sq_sub_sinh_sq r, sq_nonneg (r*sinh r)]

theorem sinhError_lower (hx : 0 < x) : -1/3 ≤ sinhError x := by
  have ha : 0 ≤ (x^2-3)*sinh x^2 + 3*x^2 := by
    apply nonneg_aux (f := fun r => (r^2-3)*sinh r^2 + 3*r^2) (by simp) _ hx.le
    intro r hr
    have h := (hasDerivAt_id' r).pow 2
    refine ⟨_, (((h.sub_const 3).fun_mul ((hasDerivAt_sinh r).pow 2)).fun_add
      (h.const_mul 3)),?_⟩
    norm_num
    linarith only [error_slope hr]
  have hs := sinh_pos_iff.mpr hx
  unfold sinhError
  field_simp
  linarith only [ha]

/-- The change in the principal part when X grows by t³/200. -/
private theorem principal_lower (hd : 0 < d) (ht : 0 < t) :
    1/(t/2)^2 - 8*0.005/d ≤ d^2/((d*t+0.005*t^3)/2)^2 := by
  field_simp
  nlinarith only [show 0 ≤ 0.000001*t^6 by positivity,show 0 ≤ d*t^4 by positivity]

theorem hyperbolic_gap (hd : 1 ≤ d) (ht : 0 < t) :
    -(d^2-1)/3 - 8*0.005/d ≤
      d^2/sinh ((d*t+0.005*t^3)/2)^2 - 1/sinh (t/2)^2 := by
  have hp := half_pos ht
  have ht' : t/2 ≤ (d*t+0.005*t^3)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hd ht.le,show 0 ≤ t^3 by positivity]
  have h := sinhError_mono hp (hp.trans_le ht') ht'
  have h₀ := mul_le_mul_of_nonneg_left (sinhError_lower hp)
    (show 0 ≤ d^2-1 by nlinarith)
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg d)
  unfold sinhError at hm h₀
  have hp' := principal_lower (zero_lt_one.trans_le hd) ht
  simp only [div_eq_mul_inv] at hm h₀ hp' ⊢
  linarith only [hm,h₀,hp']

end TetrationEnergy.Single.Contour
