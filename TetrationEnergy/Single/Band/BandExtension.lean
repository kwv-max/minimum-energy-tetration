import TetrationEnergy.Single.Band.BandLimits

/-! Full extension of the outer primitive to the three strips. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Fixed
open scoped Real

namespace Data
variable {L c T A : ℝ} {u : Cb} (d : Data L u c T A)
include d

theorem left :
    Tendsto (deriv (extended L u c)) (Maps.leftEnd T) (𝓝 (β L)) := by
  have hr : Tendsto re (Maps.leftEnd T) atBot := tendsto_comap.mono_left inf_le_left
  have hm : ∀ᶠ z in Maps.leftEnd T, z ∈ larger T :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => slab_subset T hz)
  have hl : Tendsto (deriv (extended L u c))
      (Maps.leftEnd T ⊓ 𝓟 {z | gap u c z < 2*π}) (𝓝 (β L)) :=
    d.lower_left (hr.mono_left inf_le_left)
      (eventually_inf_principal.mpr (hm.mono fun _ hz h => ⟨hz,h⟩))
  have hu : Tendsto (deriv (extended L u c))
      (Maps.leftEnd T ⊓ 𝓟 {z | 2*π < gap u c z}) (𝓝 (β L)) :=
    d.upper_left (hr.mono_left inf_le_left)
      (eventually_inf_principal.mpr (hm.mono fun _ hz h => ⟨hz,h⟩))
  have hb : Tendsto (deriv (extended L u c))
      (Maps.leftEnd T ⊓ 𝓟 (base u c)) (𝓝 (β L)) := by
    have hs : ∀ᶠ z in Maps.leftEnd T ⊓ 𝓟 (base u c), z ∈ base u c :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    exact (d.basic_left (v := id) (hr.mono_left inf_le_left) hs).congr'
      (hs.mono fun _ hz => (extended_base_deriv d.cert d.p hz).deriv.symm)
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  filter_upwards [eventually_inf_principal.mp (tendsto_iff_forall_eventually_mem.mp hl s hs),
    eventually_inf_principal.mp (tendsto_iff_forall_eventually_mem.mp hu s hs),
    eventually_inf_principal.mp (tendsto_iff_forall_eventually_mem.mp hb s hs)] with z a b e
  rcases lt_trichotomy (gap u c z) (2*π) with h|h|h
  · exact a h
  · exact e (mem_base.mpr (by rw [h];exact ⟨Real.two_pi_pos.le,le_rfl⟩))
  exact b h

theorem extension : Maps.Extension L T (extended L u c) :=
  ⟨d.cert,d.T_range,d.analytic.mono (slab_subset T),fun _ hz =>
    (d.regular (slab_subset T hz)).2.1,d.left,fun _ hz => d.reflect (slab_subset T hz),
    d.pole,d.marked⟩

end Data
end TetrationEnergy.Single.Band
