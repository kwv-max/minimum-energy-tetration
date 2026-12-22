import TetrationEnergy.Single.Kneser.KneserEndsRegular

/-!
# The signs of the two Kneser ends

The real drift estimate in the second strip becomes a signed estimate
because its boundary parametrization is increasing. Uniform control up
to the top of the strip follows from the Lipschitz inverse. The cross
ratio tends to zero at the upper fixed point along the entire lens.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate
variable {L : ℝ} {A : ℂ → ℂ} {z : ℂ}

namespace Orbit
open Weld
variable {u : Cb}

/-- A uniform comparison to a point on the lower edge, including both edges. -/
theorem inside_height_bound (h : Certificate L) (p : Inside h u) (hz : z ∈ core L) :
    ‖ψ L u z - path u z.re‖ ≤ (innerRate L)⁻¹ * θ L := by
  have hh := lipschitzOnWith_iff_dist_le_mul.mp (p.vert.chi_lipschitz p.edges)
    _ hz _ (half_core L (real_half h z.re))
  have he : dist z (z.re:ℂ) = z.im := by
    rw [dist_eq_norm,show z - (z.re:ℂ) = z.im*I by
      linear_combination -re_add_im z,norm_mul,norm_I,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_nonneg hz.1]
  have hp : ψ L u z.re = path u z.re := by simpa [Warp.point] using p.path_eq z.re
  rw [he,dist_eq_norm] at hh
  rw [← hp]
  exact hh.trans (mul_le_mul_of_nonneg_left hz.2 (inv_pos.mpr p.vert.positive).le)

theorem inside_signed_drift (h : Certificate L) (p : Inside h u) :
    ∃ C : ℝ, ∀ z ∈ core L, z.re ≤ 0 → (ψ L u z).re ≤ 4*z.re + C := by
  obtain ⟨C,_,hd⟩ := inside_real_drift h p
  refine ⟨C + (innerRate L)⁻¹ * θ L, fun z hz h₀ => ?_⟩
  have hb := (re_le_norm _).trans (inside_height_bound h p hz)
  rw [sub_re] at hb
  have hpath : (path u z.re).re ≤ 0 := by
    have hs := (path_seam p.solved.1).re_bijective.1.monotone h₀
    simpa [path] using hs
  have he := hd z.re
  have hp : ψ L u z.re = path u z.re := by simpa [Warp.point] using p.path_eq z.re
  rw [hp,abs_of_nonpos h₀,abs_of_nonpos hpath] at he
  linarith only [hb,he]

theorem cross_ratio_tendsto (h : Certificate L) :
    Tendsto (fun z => ‖(P L - z)/(z - conj (P L))‖) (𝓝 (P L)) (𝓝 0) := by
  have ht : ContinuousAt (fun z => (P L - z)/(z - conj (P L))) (P L) :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (Maps.P_ne h))
  simpa using ht.norm.tendsto

end Orbit

namespace IsKneserAbel
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem upper_strip_bound :
    ∃ C : ℝ, ∀ z ∈ core L, z.re ≤ 0 → -4*z.re ≤ 2*π*(A (J₀ L z)).im + C := by
  obtain ⟨u,hu⟩ := Weld.inside_exists h
  obtain ⟨r,hr⟩ := q.compare h (inside_sewing h hu)
  obtain ⟨C,hC⟩ := inside_signed_drift h hu
  refine ⟨C + r.re,fun z hz h₀ => ?_⟩
  have he := congrArg Complex.re (hr z hz)
  simp only [period,mul_re,mul_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat,I_re,I_im,add_re] at he
  linarith only [he,hC _ hz h₀]

/-- Approaching the upper fixed point through the whole fundamental lens. -/
theorem tendsto_im_upper :
    Tendsto (fun z => (A z).im) (𝓝[fundamental L] (P L)) atTop := by
  obtain ⟨C,hC⟩ := q.upper_strip_bound h
  apply Filter.tendsto_atTop.mpr
  intro b
  let R := min 0 ((-C-2*π*b)/4)
  have he := (cross_ratio_tendsto h).eventually (gt_mem_nhds (Real.exp_pos R))
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with w hw ht
  obtain ⟨z,hz,rfl⟩ := (fundamental_bijective h).surjOn hw
  change ‖(P L - J₀ L z)/(J₀ L z - conj (P L))‖ < Real.exp R at ht
  rw [h.cross_ratio (zone_chart (core_zone h hz)).ne,norm_exp,Real.exp_lt_exp] at ht
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp ht
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [h₁,hC _ hz h₀.le]

/-- The other fixed point is the reflected end. -/
theorem tendsto_im_lower :
    Tendsto (fun z => (A z).im) (𝓝[fundamental L] (conj (P L))) atBot := by
  have ht := conj_fundamental_tendsto L (P L)
  apply (tendsto_neg_atTop_atBot.comp ((q.tendsto_im_upper h).comp ht)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply,q.reflect h hz,conj_im,neg_neg]

end IsKneserAbel
end TetrationEnergy.Single
