import TetrationEnergy.Single.Kneser.KneserEndsApproach

/-!
# Leading derivative at the two fixed points

The derivative in the strip is the reciprocal of the vector of the inner
welding. The limiting vector is known on the whole closed graph strip.
The Möbius formula for the physical coordinates supplies the factor
that converts this into the coefficient of the logarithmic singularity.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit Weld
open scoped Real ComplexConjugate
variable {L : ℝ} {A : ℂ → ℂ} {z : ℂ}

namespace Orbit

theorem inside_velocity_left {u : Cb} {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℂ} (h : Certificate L) (p : Inside h u)
    (hm : ∀ᶠ i in l, g i ∈ core L) (ht : Tendsto (fun i => exp (g i)) l (𝓝 0)) :
    Tendsto (fun i => velocity L u (g i)) l (𝓝 (innerSlope L)⁻¹) := by
  let w := fun i => ψ L u (g i)
  have hs := path_seam p.solved.1
  obtain ⟨C,hC⟩ := inside_signed_drift h p
  have hf : Tendsto (fun i => foot u (w i)) l atBot := by
    apply tendsto_atBot.mpr
    intro b
    let R := min 0 (((path u b).re-C)/4)
    have hn := tendsto_zero_iff_norm_tendsto_zero.mp ht
    filter_upwards [hm,hn.eventually (gt_mem_nhds (Real.exp_pos R))] with i hi he
    change ‖exp (g i)‖ < Real.exp R at he
    rw [norm_exp,Real.exp_lt_exp] at he
    obtain ⟨h₀,h₁⟩ := lt_min_iff.mp he
    apply hs.re_bijective.1.le_iff_le.mp
    change (path u (Warp.parameter (path u) (w i).re)).re ≤ (path u b).re
    rw [hs.parameter_spec]
    exact (hC _ hi h₀.le).trans (by linarith only [h₁])
  have hd : ∀ᶠ i in l, (-1:ℝ) * depth u (w i) ∈ Icc 0 (2*π) := by
    filter_upwards [hm] with i hi
    have hb : w i ∈ Warp.closedBand (baseGraph u) (Warp.upper (baseGraph u)) :=
      (p.vert.chi_closed_spec p.edges hi).1
    simp only [Warp.closedBand,Warp.upper,baseGraph,mem_setOf_eq,mem_Icc] at hb
    unfold depth foot
    constructor <;> linarith
  have hl := vector_left (h0 := innerHeight L) (e := -1) h p.solved.1 hf
    (y := fun i => depth u (w i)) hd
  rw [(inner_slopes h p.solved).1] at hl
  have hn : innerSlope L ≠ 0 := div_ne_zero h.lambda_ne period_ne
  apply (hl.inv₀ hn).congr'
  filter_upwards with i
  rw [recover p.solved.1,vector,exp_neg,inv_inv]
  rfl

end Orbit

namespace IsKneserAbel
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem deriv_on_core {φ D : ℂ → ℂ} (p : Sewing L φ D) (hz : z ∈ core L) :
    (J₀ L z - P L) * deriv A (J₀ L z) = (1 + exp z) * D z / period := by
  have h₀ := ((p.coreLog_deriv h hz).sub_const (coreLog L φ 1)).div_const period
  have hd : deriv A (J₀ L z) = D z * (deriv (J₀ L) z)⁻¹ / period :=
    (q.germ_eq h (p.kneser h) ((fundamental_bijective h).mapsTo hz)).deriv_eq.trans h₀.deriv
  have hn := (zone_chart (core_zone h hz)).ne
  have hh : J₀ L z - P L = (1 + exp z) * deriv (J₀ L) z := by
    rw [Fixed.coordinate_eq _ hn,(Maps.J_deriv L hn).deriv]
    field_simp
    ring
  rw [hd,hh]
  field_simp [Maps.J_regular h hn,period_ne]

/-- Leading derivative coefficient at the upper end, including the two arcs. -/
theorem tendsto_deriv_upper :
    Tendsto (fun z => (z - P L) * deriv A z) (𝓝[fundamental L] (P L)) (𝓝 (Λ L)⁻¹) := by
  obtain ⟨u,p⟩ := inside_exists h
  let g := Function.invFunOn (J₀ L) (core L)
  have hg (x : ℂ) (hx : x ∈ fundamental L) : g x ∈ core L ∧ J₀ L (g x) = x :=
    Function.invFunOn_pos ((fundamental_bijective h).surjOn hx)
  have hm : ∀ᶠ x in 𝓝[fundamental L] (P L), g x ∈ core L :=
    by filter_upwards [self_mem_nhdsWithin] with x hx using (hg x hx).1
  have he : Tendsto (fun x => exp (g x)) (𝓝[fundamental L] (P L)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply ((cross_ratio_tendsto h).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hz,he⟩ := hg x hx
    have hh := h.cross_ratio (zone_chart (core_zone h hz)).ne
    rw [he] at hh
    exact congrArg norm hh
  have hv := inside_velocity_left h p hm he
  have hl := ((he.const_add 1).mul hv).div_const period
  have hc : (1 + 0) * (innerSlope L)⁻¹ / period = (Λ L)⁻¹ := by
    rw [add_zero,one_mul,innerSlope,inv_div]
    change (period / Λ L) / period = _
    field_simp [h.lambda_ne,period_ne]
  rw [hc] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨hz,he⟩ := hg x hx
  have hd := q.deriv_on_core h (inside_sewing h p) hz
  rw [he] at hd
  exact hd.symm

/-- The conjugate leading derivative coefficient at the lower end. -/
theorem tendsto_deriv_lower :
    Tendsto (fun z => (z - conj (P L)) * deriv A z)
      (𝓝[fundamental L] (conj (P L))) (𝓝 (conj ((Λ L)⁻¹))) := by
  have ht := (q.tendsto_deriv_upper h).comp (conj_fundamental_tendsto L (P L))
  apply (continuous_conj.continuousAt.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply,q.deriv_reflect h hz,map_mul,map_sub,conj_conj]

end IsKneserAbel
end TetrationEnergy.Single
