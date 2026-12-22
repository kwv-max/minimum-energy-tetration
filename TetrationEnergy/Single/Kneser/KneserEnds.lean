import TetrationEnergy.Single.Kneser.KneserEndsDerivative

/-!
# Endpoint behavior of the intrinsic Kneser coordinate

At the upper fixed point the exponential of the coordinate tends to zero.
At the lower fixed point its reciprocal tends to zero. Both singularities
are approached inside the fundamental domain and its two boundary arcs.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate
variable {L : ℝ} {A : ℂ → ℂ}

/-- The upper end is attained in the limit along the vertical chord. -/
theorem Orbit.chord_tendsto_upper (h : Certificate L) :
    Tendsto (fun t : ℝ => J₀ L t) atBot (𝓝[fundamental L] (P L)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨Maps.J_left L (f := Complex.ofReal) (by simpa using! tendsto_id),
    Eventually.of_forall fun t => (fundamental_bijective h).mapsTo (half_core L (real_half h t))⟩

/-- The lower end is attained in the limit along the vertical chord. -/
theorem Orbit.chord_tendsto_lower (h : Certificate L) :
    Tendsto (fun t : ℝ => J₀ L t) atTop (𝓝[fundamental L] (conj (P L))) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨Maps.J_right L (f := Complex.ofReal) (by simpa using! tendsto_id),
    Eventually.of_forall fun t => (fundamental_bijective h).mapsTo (half_core L (real_half h t))⟩

namespace IsKneserAbel

private theorem tendsto_norm_of_product {a c : ℂ} {S : Set ℂ} {f : ℂ → ℂ}
    (ha : ∀ z ∈ S, z ≠ a) (hc : c ≠ 0)
    (ht : Tendsto (fun z => (z-a)*f z) (𝓝[S] a) (𝓝 c)) :
    Tendsto (fun z => ‖f z‖) (𝓝[S] a) atTop := by
  have hh : Tendsto (fun z => ‖z-a‖) (𝓝[S] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun z : ℂ => z) (𝓝[S] a) (𝓝 a) := continuousWithinAt_id
      simpa using! (hi.sub_const a).norm
    filter_upwards [self_mem_nhdsWithin] with z hz using
      norm_pos_iff.mpr (sub_ne_zero.mpr (ha z hz))
  apply (ht.norm.pos_mul_atTop (norm_pos_iff.mpr hc) hh.inv_tendsto_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change ‖(z-a)*f z‖ * ‖z-a‖⁻¹ = _
  rw [norm_mul,mul_comm ‖z-a‖,mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ha z hz))),mul_one]

variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem tendsto_norm_upper :
    Tendsto (fun z => ‖A z‖) (𝓝[fundamental L] (P L)) atTop :=
  tendsto_atTop_mono (fun z => im_le_norm (A z)) (q.tendsto_im_upper h)

theorem tendsto_norm_lower :
    Tendsto (fun z => ‖A z‖) (𝓝[fundamental L] (conj (P L))) atTop :=
  tendsto_atTop_mono (fun z => (neg_le_abs (A z).im).trans (abs_im_le_norm _))
    (tendsto_neg_atBot_atTop.comp (q.tendsto_im_lower h))

theorem tendsto_norm_deriv_upper :
    Tendsto (fun z => ‖deriv A z‖) (𝓝[fundamental L] (P L)) atTop :=
  tendsto_norm_of_product (fun _ hz => hz.2.2.1) (inv_ne_zero h.lambda_ne)
    (q.tendsto_deriv_upper h)

theorem tendsto_norm_deriv_lower :
    Tendsto (fun z => ‖deriv A z‖) (𝓝[fundamental L] (conj (P L))) atTop :=
  tendsto_norm_of_product (fun _ hz => hz.2.2.2)
    ((map_ne_zero conj).mpr (inv_ne_zero h.lambda_ne)) (q.tendsto_deriv_lower h)

theorem tendsto_exp_upper :
    Tendsto (fun z => exp (period * A z)) (𝓝[fundamental L] (P L)) (𝓝 0) := by
  have ht := (tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2*π)).mpr
    (q.tendsto_im_upper h)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [period,Complex.norm_exp,Function.comp_def] using!
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

theorem tendsto_inv_exp_lower :
    Tendsto (fun z => (exp (period * A z))⁻¹)
      (𝓝[fundamental L] (conj (P L))) (𝓝 0) := by
  have ht := (tendsto_const_mul_atBot_of_pos (by positivity : 0 < 2*π)).mpr
    (q.tendsto_im_lower h)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [period,Complex.norm_exp,Function.comp_def,← Complex.exp_neg] using!
    Real.tendsto_exp_atBot.comp ht

theorem not_continuousWithinAt_upper : ¬ ContinuousWithinAt A (fundamental L) (P L) := by
  haveI := (chord_tendsto_upper h).neBot
  exact fun hc => not_tendsto_atTop_of_tendsto_nhds hc.tendsto.norm (q.tendsto_norm_upper h)

theorem not_continuousWithinAt_lower : ¬ ContinuousWithinAt A (fundamental L) (conj (P L)) := by
  haveI := (chord_tendsto_lower h).neBot
  exact fun hc => not_tendsto_atTop_of_tendsto_nhds hc.tendsto.norm (q.tendsto_norm_lower h)

end IsKneserAbel
end TetrationEnergy.Single
