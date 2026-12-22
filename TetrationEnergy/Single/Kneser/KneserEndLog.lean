import TetrationEnergy.Single.Kneser.KneserEnds

/-! Logarithmic upper bounds at the two ends of the Kneser lens.
The logarithmic coordinate makes its preimage a convex strip, including
both edges. Its left end corresponds to the upper fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

namespace IsKneserAbel
variable {L c : ℝ} {A : ℂ → ℂ}

private theorem lambda_inv_lt_one (h : Certificate L) : ‖(Λ L)⁻¹‖ < 1 := by
  rw [norm_inv]
  apply inv_lt_one_of_one_lt₀
  exact (show 1 < (Λ L).im by change 1 < θ L; linarith only [h.theta.1]).trans_le
    (im_le_norm _)

private theorem log_radius_eq (h : Certificate L) {z : ℂ} (hz : z ∈ core L) :
    Real.log ‖J₀ L z - P L‖ = z.re + Real.log ‖J₀ L z - conj (P L)‖ := by
  have hm := (fundamental_bijective h).mapsTo hz
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hm.2.2.2)
  have he := congrArg norm (h.cross_ratio (zone_chart (core_zone h hz)).ne)
  rw [norm_div,norm_sub_rev,norm_exp,div_eq_iff hq.ne'] at he
  rw [he,Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp]

variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

private theorem strip_growth {b : ℂ} (hc : ‖(Λ L)⁻¹ - b‖ < c) :
    ∃ R B : ℝ, ∀ z ∈ core L, z.re ≤ R → ‖A (J₀ L z) - b*z‖ ≤ B - c*z.re := by
  let g (z : ℂ) := (J₀ L z - P L)*deriv A (J₀ L z)/(1+exp z)
  let l := comap Complex.re atBot ⊓ 𝓟 (core L)
  have hm : ∀ᶠ z in l, z ∈ core L :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
  have hr : Tendsto Complex.re l atBot := tendsto_comap.mono_left inf_le_left
  have ht : Tendsto (J₀ L) l (𝓝[fundamental L] (P L)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Maps.J_left L (f := id) hr,
      hm.mono fun _ hz => (fundamental_bijective h).mapsTo hz⟩
  have he : Tendsto exp l (𝓝 (0:ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_exp,Function.comp_def] using Real.tendsto_exp_atBot.comp hr
  have hg : Tendsto g l (𝓝 ((Λ L)⁻¹)) := by
    simpa only [Function.comp_def,add_zero,div_one,g] using!
      ((q.tendsto_deriv_upper h).comp ht).div (he.const_add 1) (by simp)
  obtain ⟨R,hR⟩ := eventually_atBot.mp (eventually_comap.mp (eventually_inf_principal.mp
    ((hg.sub_const b).norm.eventually (gt_mem_nhds hc))))
  let K := core L ∩ {z : ℂ | z.re ≤ R}
  have hconv : Convex ℝ K :=
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le (θ L))).inter
      (convex_halfSpace_re_le R)
  have hd (z : ℂ) (hz : z ∈ K) : HasDerivWithinAt (A ∘ J₀ L) (g z) K z := by
    have hn := (zone_chart (core_zone h hz.1)).ne
    have hh := (q.analytic _ ((fundamental_bijective h).mapsTo hz.1)).differentiableAt.hasDerivAt
    apply HasDerivAt.hasDerivWithinAt
    apply (hh.comp z (Maps.J_deriv L hn)).congr_deriv
    unfold g
    rw [Fixed.coordinate_eq _ hn]
    field_simp
    ring
  have hd' (z : ℂ) (hz : z ∈ K) :
      HasDerivWithinAt (fun w => A (J₀ L w) - b*w) (g z - b) K z := by
    have hi : HasDerivWithinAt (fun w : ℂ => b*w) b K z :=
      by simpa using (((hasDerivAt_id' z).const_mul b).hasDerivWithinAt (s := K))
    exact (hd z hz).sub hi
  have hb (z : ℂ) (hz : z ∈ K) : ‖g z - b‖ ≤ c := (hR _ hz.2 z rfl hz.1).le
  have h₀ : (R:ℂ) ∈ K := ⟨⟨le_rfl,h.root.angle.1.le⟩,by simp⟩
  refine ⟨R,‖A (J₀ L R) - b*R‖ + c*(R + θ L),?_⟩
  intro z hz hz'
  have hi := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb h₀ (show z ∈ K from ⟨hz,hz'⟩)
  have hl : ‖z - R‖ ≤ R + θ L - z.re := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,abs_of_nonneg hz.1,
      abs_of_nonpos (sub_nonpos.mpr hz')]
    linarith only [hz.2]
  have hle := hi.trans (mul_le_mul_of_nonneg_left hl ((norm_nonneg _).trans hc.le))
  exact (norm_le_norm_sub_add (A (J₀ L z) - b*z) (A (J₀ L R) - b*R)).trans (by linarith only [hle])

/-- Subtracting a multiple of the real logarithm reduces the coefficient
in the bound to any number above the remaining slope in the strip. -/
theorem log_error_bound {b : ℂ} (hc : ‖(Λ L)⁻¹ - b‖ < c) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[fundamental L] (P L),
      ‖A z - b*(Real.log ‖z - P L‖ : ℂ)‖ ≤ C - c * Real.log ‖z - P L‖ := by
  obtain ⟨R,B,hb⟩ := q.strip_growth h hc
  let u (w : ℂ) := Real.log ‖w - conj (P L)‖
  let M := |u (P L)| + 1
  have hu : ContinuousAt u (P L) := (continuousAt_id.sub continuousAt_const).norm.log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Maps.P_ne h)))
  have hm : ∀ᶠ w in 𝓝[fundamental L] (P L), |u w| < M :=
    (hu.abs.continuousWithinAt).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨B + c*M + ‖b‖*(M + θ L),?_⟩
  have ht := (cross_ratio_tendsto h).mono_left (nhdsWithin_le_nhds (s := fundamental L))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (Real.exp_pos R)),hm]
    with w hw hR hM
  obtain ⟨z,hz,rfl⟩ := (fundamental_bijective h).surjOn hw
  change ‖(P L - J₀ L z)/(J₀ L z - conj (P L))‖ < Real.exp R at hR
  rw [h.cross_ratio (zone_chart (core_zone h hz)).ne,norm_exp,Real.exp_lt_exp] at hR
  have he : Real.log ‖J₀ L z - P L‖ = z.re + u (J₀ L z) := log_radius_eq h hz
  have hv : ‖z - (Real.log ‖J₀ L z - P L‖ : ℂ)‖ ≤ M + θ L := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,abs_of_nonneg hz.1,he,
      sub_add_cancel_left,abs_neg]
    exact add_le_add hM.le hz.2
  rw [show A (J₀ L z) - b*(Real.log ‖J₀ L z - P L‖ : ℂ) =
    (A (J₀ L z) - b*z) + b*(z - (Real.log ‖J₀ L z - P L‖ : ℂ)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (hb z hz hR.le) (mul_le_mul_of_nonneg_left hv (norm_nonneg b))).trans
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM.le)
    ((norm_nonneg _).trans hc.le)]

/-- Any coefficient above the norm of the leading derivative coefficient
works for the logarithmic upper bound, including on both boundary arcs. -/
theorem log_bound_upper_of_lt (hc : ‖(Λ L)⁻¹‖ < c) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[fundamental L] (P L), ‖A z‖ ≤ B - c * Real.log ‖z - P L‖ := by
  simpa only [zero_mul,sub_zero] using
    q.log_error_bound h (b := 0) (c := c) (by simpa using hc)

theorem log_bound_lower_of_lt (hc : ‖(Λ L)⁻¹‖ < c) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[fundamental L] (conj (P L)),
      ‖A z‖ ≤ B - c * Real.log ‖z - conj (P L)‖ := by
  obtain ⟨B,hB⟩ := q.log_bound_upper_of_lt h hc
  refine ⟨B,?_⟩
  filter_upwards [self_mem_nhdsWithin,(conj_fundamental_tendsto L (P L)).eventually hB]
    with z hz he
  rw [q.reflect h hz,norm_conj,← norm_conj (conj z - P L),map_sub,conj_conj] at he
  exact he

theorem log_bound_upper :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[fundamental L] (P L), ‖A z‖ ≤ C - Real.log ‖z - P L‖ := by
  simpa only [one_mul] using q.log_bound_upper_of_lt h (lambda_inv_lt_one h)

theorem log_bound_lower :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[fundamental L] (conj (P L)),
      ‖A z‖ ≤ C - Real.log ‖z - conj (P L)‖ := by
  simpa only [one_mul] using q.log_bound_lower_of_lt h (lambda_inv_lt_one h)

end IsKneserAbel
end TetrationEnergy.Single

