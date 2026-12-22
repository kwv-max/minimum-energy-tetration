import TetrationEnergy.Single.Kneser.KneserEndLog

/-! Leading logarithmic asymptotics at both fixed points, using the real
logarithm of the distance and allowing approach on the boundary arcs. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped ComplexConjugate

namespace IsKneserAbel
variable {L : ℝ} {A : ℂ → ℂ}

private theorem tendsto_log_distance :
    Tendsto (fun z => Real.log ‖z - P L‖) (𝓝[fundamental L] (P L)) atBot := by
  have hr : Tendsto (fun z => ‖z - P L‖) (𝓝[fundamental L] (P L)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun z : ℂ => z) (𝓝[fundamental L] (P L)) (𝓝 (P L)) :=
        continuousWithinAt_id
      simpa using! (hi.sub_const (P L)).norm
    filter_upwards [self_mem_nhdsWithin] with z hz using
      norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2.1)
  exact Real.tendsto_log_nhdsGT_zero.comp hr

variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem tendsto_log_upper :
    Tendsto (fun z => A z / (Real.log ‖z - P L‖ : ℂ))
      (𝓝[fundamental L] (P L)) (𝓝 ((Λ L)⁻¹)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := q.log_error_bound h (b := (Λ L)⁻¹) (c := ε/2)
    (by rw [sub_self,norm_zero]; exact half_pos hε)
  have ht := tendsto_log_distance (L := L)
  filter_upwards [hB,ht.eventually (eventually_lt_atBot (min 0 (-(B/(ε/2)))))] with z hz hlt
  obtain ⟨hn,hm⟩ := lt_min_iff.mp hlt
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne
  have hsmall := (div_lt_iff₀ (half_pos hε)).mp
    (show B/(ε/2) < -Real.log ‖z - P L‖ by linarith only [hm])
  rw [dist_eq_norm,div_sub' hn',mul_comm _ ((Λ L)⁻¹),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_neg hn,div_lt_iff₀ (neg_pos.mpr hn)]
  linarith only [hz,hsmall]

theorem tendsto_log_lower :
    Tendsto (fun z => A z / (Real.log ‖z - conj (P L)‖ : ℂ))
      (𝓝[fundamental L] (conj (P L))) (𝓝 (conj ((Λ L)⁻¹))) := by
  have ht := (q.tendsto_log_upper h).comp (conj_fundamental_tendsto L (P L))
  apply (continuous_conj.continuousAt.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply,q.reflect h hz,map_div₀,conj_conj,conj_ofReal]
  rw [← norm_conj (conj z - P L),map_sub,conj_conj]

end IsKneserAbel
end TetrationEnergy.Single
