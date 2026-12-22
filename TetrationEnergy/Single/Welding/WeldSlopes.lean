import TetrationEnergy.Single.Welding.WeldPeriod

/-! The height of the second side is forced, rather than prescribed. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Filter Topology Fixed
open scoped Real ComplexConjugate

variable {L h0 e : ℝ} {b : Box} {u : Cb}

theorem Solves.slopes (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hw : b.width < π/2) (hu : Solves b L h0 e u)
    {v : ℂ} {s : ℝ} (hp : 0 < v.re) (hn : ‖v‖ = Real.exp (-h0))
    (hs : (ℓ L:ℂ) + s*I = -I * (e:ℂ) * ((2*π:ℂ)*v)) :
    limitVector L h0 e u = v ∧ endpoint L h0 e u = (s:ℂ)*I := by
  have hc := hu.period_eq h he hb
  have hi : (limitVector L h0 e u).im = v.im := by
    have h₁ := congrArg Complex.re hc
    have h₂ := congrArg Complex.re hs
    simp [hu.endpoint_real h he hb] at h₁ h₂
    have hn' : e ≠ 0 := abs_pos.mp (by rw [he]; norm_num)
    have hp' : π ≠ 0 := Real.pi_ne_zero
    apply mul_left_cancel₀ (show e*(2*π) ≠ 0 by positivity)
    linear_combination h₂ - h₁
  have hh : ‖limitVector L h0 e u‖^2 = ‖v‖^2 := by rw [hu.norm_limit h he hb,hn]
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hi] at hh
  have hm : limitVector L h0 e u = v := by
    apply Complex.ext _ hi
    have ht := limit_re_pos h hu.1 he hb hw
    nlinarith
  rw [hm,← hs] at hc
  exact ⟨hm,add_left_cancel hc⟩

def innerSlope (L : ℝ) := Λ L / (2*(π:ℂ)*I)

theorem inner_period (L : ℝ) : (ℓ L:ℂ) + θ L*I =
    -I * ((-1 : ℝ):ℂ) * ((2*π:ℂ)*innerSlope L) := by
  rw [innerSlope,ofReal_neg,ofReal_one]
  have he : (ℓ L:ℂ) + θ L*I = Λ L := by apply Complex.ext <;> simp [Λ]
  rw [he]
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  field_simp

theorem outer_period (L : ℝ) : (ℓ L:ℂ) + ((θ L - 2*π:ℝ):ℂ)*I =
    -I * ((1 : ℝ):ℂ) * ((2*π:ℂ)*β L) := by
  have h := inner_period L
  rw [innerSlope,ofReal_neg,ofReal_one] at h
  rw [β,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_one]
  linear_combination h

theorem outer_slopes (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) :
    limitVector L (h₀ L) 1 u = β L ∧ endpoint L (h₀ L) 1 u = ((θ L-2*π : ℝ):ℂ)*I := by
  refine hu.slopes h abs_one (outer_bounds h) ?_ ?_ ?_ (outer_period L)
  · change 0.132 < π/2
    linarith [Real.pi_gt_three]
  · exact lt_trans (by norm_num) h.d.1
  · rw [h₀,neg_neg,Real.exp_log (norm_pos_iff.mpr h.beta_ne)]

theorem inner_slopes (h : Certificate L) (hu : Solves (inner h) L (innerHeight L) (-1) u) :
    limitVector L (innerHeight L) (-1) u = innerSlope L ∧
      endpoint L (innerHeight L) (-1) u = (θ L:ℂ)*I := by
  refine hu.slopes h (by norm_num) (inner_bounds h) ?_ ?_ ?_ (inner_period L)
  · change 0.47 < π/2
    linarith [Real.pi_gt_three]
  · have hm : (innerSlope L).re = 1 - (β L).re := by simp [β,innerSlope]
    linarith [h.d.2]
  · have hh : 0 < ‖Λ L‖ := norm_pos_iff.mpr h.lambda_ne
    rw [innerHeight,Real.exp_neg,Real.exp_log (by positivity),inv_div,innerSlope]
    simp [abs_of_pos Real.pi_pos]

end TetrationEnergy.Single.Weld
