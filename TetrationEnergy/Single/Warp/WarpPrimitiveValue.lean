import TetrationEnergy.Single.Warp.WarpPrimitiveFiber

/-! Explicit primitive on the oriented graph strip. The formula makes
sense and is continuous on all of ℂ. Both edge values and both coordinate
increments are computed before taking a complex derivative. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Primitive
open scoped Real

variable {b : Box} {u : Cb} {e x y r s : ℝ} {F : ℂ → ℂ}

/-- The real coordinate of z fixes the parameter of the vertical fiber. -/
def primitive (u : Cb) (e : ℝ) (F : ℂ → ℂ) (z₀ z : ℂ) : ℂ :=
  (foot u z : ℂ) + z₀ + verticalIntegral (along u e F) (foot u z) (e * depth u z)

theorem primitive_continuous (hu : mapsBox b u) (e : ℝ) (hc : Continuous F) (z₀ : ℂ) :
    Continuous (primitive u e F z₀) := by
  have h := vertical_continuous (along_continuous u e hc)
  exact ((continuous_ofReal.comp (foot_cont hu)).add continuous_const).add
    (h.comp₂ (foot_cont hu) (continuous_const.mul (depth_cont hu)))

theorem primitive_spot (hu : mapsBox b u) (he : |e| = 1) (F : ℂ → ℂ)
    (z₀ : ℂ) (x r : ℝ) :
    primitive u e F z₀ (spot u e x r) = (x:ℂ) + z₀ + verticalIntegral (along u e F) x r := by
  rw [primitive,spot,foot_atFiber hu,depth_atFiber hu,orient he]

theorem primitive_atFiber (hu : mapsBox b u) (he : |e| = 1) (F : ℂ → ℂ)
    (z₀ : ℂ) (x r : ℝ) :
    primitive u e F z₀ (atFiber u x (e*r)) =
      (x:ℂ) + z₀ - I * (e:ℂ) * ∫ t in (0:ℝ)..r, F (atFiber u x (e*t)) := by
  rw [← spot,primitive_spot hu he]
  simp only [verticalIntegral,along,spot,direction,intervalIntegral.integral_mul_const]
  ring

theorem primitive_head (hu : mapsBox b u) (e : ℝ) (F : ℂ → ℂ) (z₀ : ℂ) (x : ℝ) :
    primitive u e F z₀ (path u x) = (x:ℂ) + z₀ := by
  have h₁ : foot u (path u x) = x := (path_seam hu).parameter_left x
  have h₂ : depth u (path u x) = 0 := by rw [depth,h₁,sub_self]
  simp [primitive,h₁,h₂,verticalIntegral]

theorem primitive_along (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (z₀ : ℂ) (x r s : ℝ) :
    primitive u e F z₀ (spot u e x s) - primitive u e F z₀ (spot u e x r) =
      ∫ v in r..s, along u e F x v := by
  rw [primitive_spot hu he,primitive_spot hu he,add_sub_add_left_eq_sub]
  exact vertical_sub (along_continuous u e hc) x r s

theorem primitive_across (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    (z₀ : ℂ) (x y : ℝ) (hr : r ∈ Icc 0 (2*π)) :
    primitive u e F z₀ (spot u e y r) - primitive u e F z₀ (spot u e x r) =
      ∫ t in x..y, across u e F t r := by
  rw [primitive_spot hu he,primitive_spot hu he,across_integral hu he hc hd h₀ x y hr]
  abel

/-- A prescribed real-parameter primitive along the opposite seam determines
the boundary values, up to the one constant at x = 0. -/
theorem primitive_tail (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    {g : ℝ → ℂ} (hg : ∀ x, HasDerivAt g
      (F (atFiber u x (e*(2*π))) * exp (u x)) x) (hg₀ : g 0 = 0)
    (z₀ : ℂ) (x : ℝ) :
    primitive u e F z₀ (atFiber u x (e*(2*π))) =
      primitive u e F z₀ (atFiber u 0 (e*(2*π))) + g x := by
  have hr := right_mem_Icc.mpr Real.two_pi_pos.le
  have hi := primitive_across hu he hc hd h₀ z₀ 0 x hr
  have hi' : (∫ t in (0:ℝ)..x, across u e F t (2*π)) = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
      (((across_continuous u e hc).uncurry_right (2*π)).intervalIntegrable _ _)
  rw [hi',hg₀,sub_zero] at hi
  exact sub_eq_iff_eq_add'.mp hi

theorem primitive_tail_real (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg₀ : g 0 = 0)
    (h₂ : ∀ x, F (atFiber u x (e*(2*π))) * exp (u x) = ((deriv g x : ℝ) : ℂ))
    (z₀ : ℂ) (x : ℝ) :
    primitive u e F z₀ (atFiber u x (e*(2*π))) =
      primitive u e F z₀ (atFiber u 0 (e*(2*π))) + (g x:ℂ) := by
  apply primitive_tail hu he hc hd h₀ (g := fun t => (g t:ℂ))
  · intro t
    rw [h₂]
    exact (hg t).hasDerivAt.ofReal_comp
  · simp [hg₀]

end TetrationEnergy.Single.Weld
