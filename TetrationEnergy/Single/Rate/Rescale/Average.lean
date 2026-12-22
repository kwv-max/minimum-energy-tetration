import TetrationEnergy.Single.Rate.Rescale.AverageDerivative
import TetrationEnergy.Single.Rate.Rescale.AverageEnvelope

/-!
# Uniform tilted average bound from the jump estimate

The change in the translated average is bounded by a constant times
the prescribed algebraic decay. The constant is explicit and independent
of the function, the order and the location of the cutoff.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology MeasureTheory
variable {D : ℂ} {R p c C : ℝ} {f : ℂ → ℂ}

theorem tilted_variation (n : ℕ) (hd : D ≠ 0) (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    (ha : ∀ x : ℝ, x < R → ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f ((x:ℂ) + (t:ℂ)*D))
    (hj : ∀ x : ℝ, x < R → ‖f ((x:ℂ)+D) - f x‖ ≤
      C * Real.exp (p*x) * Real.exp (-c*((n:ℝ)+1)*Real.exp x))
    (x : ℝ) (hx : x < R) (y : ℝ) (hy : y ≤ x) :
    ‖tilted D f x - tilted D f y‖ ≤ tiltedConstant D p c C * decay p n := by
  let k := (n:ℝ)+1
  let b := c/2*k
  let M := tiltedConstant D p c C * decay p n
  let J := fun t : ℝ => (f ((t:ℂ)+D) - f t)/D
  have hk : 0 < k := by unfold k; positivity
  have hb : 0 < b := mul_pos (half_pos hc) hk
  have hM : 0 < M := mul_pos (tiltedConstant_pos hd hp hc hC) (Real.rpow_pos_of_pos hk _)
  have hdJ (t : ℝ) (ht : t ∈ uIcc y x) : HasDerivAt (tilted D f) (J t) t := by
    rw [uIcc_of_le hy] at ht
    exact tilted_hasDerivAt hd ha t (ht.2.trans_lt hx)
  have hJ : ContinuousOn J (Icc y x) := by
    intro t ht
    have ht' := ht.2.trans_lt hx
    have h₁ : AnalyticAt ℂ f ((t:ℂ)+D) := by
      simpa using ha t ht' 1 (right_mem_Icc.mpr zero_le_one)
    have h₀ : AnalyticAt ℂ f t := by
      simpa using ha t ht' 0 (left_mem_Icc.mpr zero_le_one)
    have hγ : Continuous (fun t : ℝ => (t:ℂ)+D) := by fun_prop
    have h₁' := h₁.continuousAt.comp_of_eq (hγ.continuousAt (x := t)) rfl
    have h₀' := h₀.continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact ((h₁'.sub h₀').div_const D).continuousWithinAt
  have hi := hJ.intervalIntegrable_of_Icc (μ := volume) hy
  have he (t : ℝ) (ht : t ∈ Icc y x) : ‖J t‖ ≤ M * endKernel b t := by
    unfold J
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hj t (ht.2.trans_lt hx)) (norm_nonneg D)).trans
      (tilted_envelope hd hp hc hC hk t)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hdJ hi]
  refine (intervalIntegral.norm_integral_le_integral_norm hy).trans ?_
  have hi' := ((endKernel_cont b).intervalIntegrable (μ := volume) y x).const_mul M
  refine (intervalIntegral.integral_mono_on hy hi.norm hi' he).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_of_le_one_right hM.le (endKernel_mass hb y x)

/-- The normalization at the left end fixes the integration constant. -/
theorem tilted_bound (n : ℕ) (hd : D ≠ 0) (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    (ha : ∀ x : ℝ, x < R → ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f ((x:ℂ) + (t:ℂ)*D))
    (hz : Tendsto (tilted D f) atBot (𝓝 0))
    (hj : ∀ x : ℝ, x < R → ‖f ((x:ℂ)+D) - f x‖ ≤
      C * Real.exp (p*x) * Real.exp (-c*((n:ℝ)+1)*Real.exp x))
    (x : ℝ) (hx : x < R) :
    ‖tilted D f x‖ ≤ tiltedConstant D p c C * decay p n := by
  have ht : Tendsto (fun y => ‖tilted D f x - tilted D f y‖) atBot (𝓝 ‖tilted D f x‖) := by
    simpa using (hz.const_sub (tilted D f x)).norm
  apply le_of_tendsto ht
  exact (eventually_le_atBot x).mono (tilted_variation n hd hp hc hC ha hj x hx)

theorem tilted_small {E : ℕ → ℂ → ℂ}
    (hd : D ≠ 0) (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    (ha : ∀ n, ∀ x : ℝ, x < R → ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ (E n) ((x:ℂ) + (t:ℂ)*D))
    (hz : ∀ n, Tendsto (tilted D (E n)) atBot (𝓝 0))
    (hj : ∀ n, ∀ x : ℝ, x < R → ‖E n ((x:ℂ)+D) - E n x‖ ≤
      C * Real.exp (p*x) * Real.exp (-c*((n:ℝ)+1)*Real.exp x)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ∀ x : ℝ, x < R → ‖tilted D (E n) x‖ ≤ B * decay p n :=
  ⟨tiltedConstant D p c C,tiltedConstant_pos hd hp hc hC,
    fun n => tilted_bound n hd hp hc hC (ha n) (hz n) (hj n)⟩

end TetrationEnergy.Single.Rate
