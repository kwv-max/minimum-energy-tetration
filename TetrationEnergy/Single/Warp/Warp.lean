import TetrationEnergy.Single.Warp.WarpBoundary
import TetrationEnergy.Single.Warp.WarpBounds
import TetrationEnergy.Single.Warp.WarpImage

/-! Inverse coordinates for §§2, 4 and 5 of WeldingGeometry.
The primitive and its boundary values are inputs to the geometric step.
The seam determines the source graphs. The vertical and horizontal
theorems give actual inverses, their regularity, and their ranges. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Real
open Complex (I)
open scoped ComplexConjugate NNReal

/-- The simultaneous translation of the two graphs and the primitive.
The returned Vertical and FlatBoundary witnesses give access to the
quantitative and reflection theorems, as well as the normalized inverse. -/
theorem Seam.coordinates {γ : ℝ → ℂ} {d θ A B : ℝ} {σ H : ℂ → ℂ} {g : ℝ → ℝ}
    (p : Seam γ d) (hs : ∀ s, γ (-s) = -conj (γ s)) (hθ : θ ≤ π)
    (hc : ContinuousOn σ (closedBand (bottom γ) (upper (bottom γ))))
    (hd : ∀ z ∈ band (bottom γ) (upper (bottom γ)), HasDerivAt σ (Complex.exp (-H z)) z)
    (ha : A ∈ Ico 0 (π/2))
    (hm : ∀ z ∈ band (bottom γ) (upper (bottom γ)), (H z).re ∈ Icc 0 B ∧ |(H z).im| ≤ A)
    (hr : ∀ z ∈ band (bottom γ) (upper (bottom γ)), H (-conj z) = conj (H z))
    (ht : ∀ s, σ (γ s) = point s (2*π))
    (hb : ∀ s, σ (γ s - 2*(π:ℂ)*I) = point (g s) θ) :
    ∃ c : ℝ, let τ := move c (bottom γ)
             let Φ := translate c σ
             let χ := chi Φ τ (upper τ)
             Vertical τ (upper τ) (Real.exp (-B)*Real.cos A) Φ ∧
             FlatBoundary Φ τ (upper τ) θ (2*π) ∧
             BijOn Φ (band τ (upper τ)) (flat θ (2*π)) ∧
             BijOn Φ (closedBand τ (upper τ)) (closedFlat θ (2*π)) ∧
             ContinuousOn χ (closedFlat θ (2*π)) ∧
             AnalyticOnNhd ℂ χ (flat θ (2*π)) ∧
             (∀ w ∈ flat θ (2*π), deriv χ w = Complex.exp (translate c H (χ w))) ∧
             (∀ w ∈ closedFlat θ (2*π), χ (-conj w) = -conj (χ w)) ∧
             χ (point 0 π) = point 0 π ∧
             (∀ r, χ (point r (2*π)) = χ (point (g r) θ) + 2*(π:ℂ)*I) ∧
             (∀ r, χ (point r (2*π)) = γ r + (c:ℂ)*I) := by
  have hv : Vertical (bottom γ) (upper (bottom γ)) (Real.exp (-B)*Real.cos A) σ :=
    (vertical_exp (t := upper (bottom γ)) p.continuous_bottom (p.continuous_bottom.add continuous_const)
    (fun _ => lt_add_of_pos_right _ (by positivity : (0:ℝ) < 2*π)) hc hd ha hm).1
  have he := p.bottom_even hs
  have he' (x : ℝ) : upper (bottom γ) (-x) = upper (bottom γ) x := by simp [upper,he]
  have hsym := exp_deriv_reflect he he' hd hr
  obtain ⟨c,v,hf,h₀,h₁,h₂⟩ := p.welded hv hs hsym hθ ht hb
  refine ⟨c,v,hf,v.bijective_open hf,v.bijective_closed hf,v.chi_continuous hf,
    v.chi_analytic hf.covers,?_,?_,h₀,h₁,h₂⟩
  · have hdt (z : ℂ) (hz : z ∈ band (move c (bottom γ)) (upper (move c (bottom γ)))) :
        HasDerivAt (translate c σ) (Complex.exp (-translate c H z)) z := by
      rw [← move_upper] at hz
      have hi := (hv.translate_deriv hz).hasDerivAt
      rw [(hd _ (translate_mem.mpr hz)).deriv] at hi
      exact hi
    exact fun _ hw => v.chi_exp hf hdt hw
  · have hσ := p.reflection hv hs hsym (ht 0)
    intro w hw
    have hw' : -conj w ∈ closedFlat θ (2*π) := by
      simpa only [closedFlat,mem_setOf_eq,Complex.neg_im,Complex.conj_im,neg_neg] using hw
    have hf' := p.flat_boundary ht hb
    rw [← move_upper,hv.chi_translated hf' c hw,hv.chi_translated hf' c hw',
      hv.chi_reflect hf' he he' hσ hw]
    simp [add_comm]

/-- In the notation of §4, the derivative bound need only hold on the open
strip. The inverse is analytic at all points with |Im w| ≤ 0.73 θ. -/
theorem g_range {θ : ℝ} {g : ℂ → ℂ} (hθ : 0 < θ)
    (hc : ContinuousOn g (closedFlat (-θ) θ)) (hd : DifferentiableOn ℂ g (flat (-θ) θ))
    (hl : ∀ z ∈ flat (-θ) θ, 0.73 < (deriv g z).re) (hr : ∀ x : ℝ, (g x).im = 0) :
    InjOn g (closedFlat (-θ) θ) ∧
    ∀ w : ℂ, |w.im| ≤ 0.73*θ →
      |(inverse g θ w).im| < θ ∧ g (inverse g θ w) = w ∧
      AnalyticAt ℂ (inverse g θ) w ∧
      HasStrictDerivAt (inverse g θ) (deriv g (inverse g θ w))⁻¹ w := by
  have m : RealStrip g θ 0.73 := ⟨hθ,by norm_num,hc,hd,hl,hr⟩
  refine ⟨m.injective,fun w hw => ?_⟩
  have hz : w ∈ closedFlat (-(0.73*θ)) (0.73*θ) := abs_le.mp hw
  exact ⟨abs_lt.mpr (m.inverse_spec hz).1,(m.inverse_spec hz).2,m.inverse_analytic _ hz,
    m.inverse_deriv hz⟩

end TetrationEnergy.Single.Warp
