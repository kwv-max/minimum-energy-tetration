import TetrationEnergy.Single.Geometry.MapsExponential

/-! The two base enclosures already imply the numerical separation
needed for the lower-edge inequality. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Real Fixed
open scoped ComplexConjugate
variable {L T d κ : ℝ} {z : ℂ}

private theorem norm_point (L : ℝ) : ‖P L‖^2 = m L^2 + Y L^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,P]
  simp [sq]

private theorem endpoint_two :
    gauge (P (log 2)) ≤ 1.78 := by
  have hs : ‖P (log 2)‖^2 ≤ 1.78^2 := by
    rw [norm_point]
    linarith only [pow_le_pow_left₀ two_m.positive.le two_m.hi 2,
      pow_le_pow_left₀ two_Y.positive.le two_Y.hi 2]
  refine max_le (le_of_sq_le_sq hs (by norm_num)) (le_of_sq_le_sq ?_ (by norm_num))
  rw [sq_dist_one]
  change ‖P (log 2)‖^2 + 1 - 2*m (log 2) ≤ _
  linarith only [hs,two_m.lo]

private theorem endpoint_e :
    ‖P 1‖ ≤ 1.38 ∧ gauge (P 1) ≤ 1.51 := by
  have hs : ‖P 1‖^2 ≤ 1.38^2 := by
    rw [norm_point]
    linarith only [pow_le_pow_left₀ e_m.positive.le e_m.hi 2,
      pow_le_pow_left₀ e_Y.positive.le e_Y.hi 2]
  have hn := le_of_sq_le_sq hs (by norm_num)
  refine ⟨hn,max_le (by linarith) (le_of_sq_le_sq ?_ (by norm_num))⟩
  rw [sq_dist_one,norm_point]
  change m 1^2 + Y 1^2 + 1 - 2*m 1 ≤ _
  linarith only [pow_le_pow_left₀ e_m.positive.le e_m.hi 2,
    pow_le_pow_left₀ e_Y.positive.le e_Y.hi 2,e_m.lo]

theorem endpoint_estimates (hc : Contour.BaseBounds L T d)
    (hκ : κ = Y L * d / sin T) :
    gauge (P L) ≤ κ - 0.12 ∧ ‖P L‖ ≤ 1.78 ∧ 1 + 1.25*‖P L‖ ≤ (κ - 0.03)^2 := by
  rcases hc with ⟨rfl,hT,hd⟩ | ⟨rfl,hT,hd⟩
  · have hκ' := (Contour.radius_two hT hd hκ).le
    have hp := endpoint_two
    have hn := (le_max_left _ _).trans hp
    refine ⟨by linarith,hn,?_⟩
    nlinarith only [hn,hκ']
  have hκ' := (Contour.radius_e hT hd hκ).le
  obtain ⟨hn,hp⟩ := endpoint_e
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith only [hn,hκ']

theorem gauge_translate {x y : ℂ} {r : ℝ} (h : ‖x-y‖ ≤ r) :
    gauge x ≤ gauge y + r := by
  have h₀ := (le_max_left ‖y‖ ‖y-1‖)
  have h₁ := (le_max_right ‖y‖ ‖y-1‖)
  unfold gauge
  exact max_le (by linarith only [h,h₀,norm_le_norm_sub_add x y])
    (by linarith only [h,h₁,norm_sub_le_norm_sub_add_norm_sub x y 1])

end TetrationEnergy.Single.Maps
