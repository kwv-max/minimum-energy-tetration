import TetrationEnergy.Single.Slit.TowerEndsBound
import TetrationEnergy.Single.Slit.PointEnds

/-! The upper limit of the complex tower is uniform on each vertical strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Fixed Orbit

variable {L : ℝ} {A : ℂ → ℂ}

theorem tower_upper_estimate (q : IsKneserAbel L A) (h : Certificate L) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ z in comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B},
      ‖tower L A z - P L‖ ≤ C * Real.sqrt ‖basePoint L A z - P L‖ := by
  obtain ⟨C,hC,hb⟩ := tower_bound_at_upper q h B
  refine ⟨C,hC,eventually_inf_principal.mpr ?_⟩
  filter_upwards [(basePoint_upper q h).eventually hb] with z hz hB
  exact hz z _ (represents q z) hB

theorem tower_upper (q : IsKneserAbel L A) (h : Certificate L) (B : ℝ) :
    Tendsto (tower L A) (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}) (𝓝 (P L)) := by
  obtain ⟨C,_,hc⟩ := tower_upper_estimate q h B
  have ht := (basePoint_upper q h).mono_right nhdsWithin_le_nhds
  have hu : Tendsto (fun z => C * Real.sqrt ‖basePoint L A z - P L‖)
      (comap Complex.im atTop) (𝓝 0) := by
    simpa only [sub_self,norm_zero,Real.sqrt_zero,mul_zero] using
      ((ht.sub_const (P L)).norm.sqrt.const_mul C)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hc (hu.mono_left inf_le_left)

end TetrationEnergy.Single.Slit
