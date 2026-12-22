import TetrationEnergy.Single.Rate.Basic

/-!
# Averages over translated complex segments

The tilted average integrates against the real parameter on the unit
interval. Its norm bound is independent of the length and direction of
the segment.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology MeasureTheory
variable {D : ℂ} {f : ℂ → ℂ} {x : ℝ}

def tilted (D : ℂ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, f ((x:ℂ) + (t:ℂ)*D)

theorem norm_tilted_le {B : ℝ} (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖f ((x:ℂ) + (t:ℂ)*D)‖ ≤ B) :
    ‖tilted D f x‖ ≤ B := by
  have hm (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖f ((x:ℂ) + (t:ℂ)*D)‖ ≤ B := by
    rw [uIoc_of_le zero_le_one] at ht
    exact hb t (Ioc_subset_Icc_self ht)
  simpa only [tilted,sub_zero,abs_one,mul_one] using!
    intervalIntegral.norm_integral_le_of_norm_le_const hm

theorem tilted_limit_zero
    (ht : TendstoUniformlyOn (fun (x t : ℝ) => f ((x:ℂ) + (t:ℂ)*D)) 0 atBot (Icc 0 1)) :
    Tendsto (tilted D f) atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε)] with x hx
  rw [dist_zero_right]
  refine (norm_tilted_le ?_).trans_lt (half_lt_self hε)
  intro t ht'
  simpa only [Pi.zero_apply,dist_zero_left] using (hx t ht').le

theorem tilted_limit {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {s : Set ℂ}
    (ht : TendstoLocallyUniformlyOn F f l s) (ha : ∀ᶠ i in l, ContinuousOn (F i) s)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, (x:ℂ) + (t:ℂ)*D ∈ s) :
    Tendsto (fun i => tilted D (F i) x) l (𝓝 (tilted D f x)) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  let γ := fun t : ℝ => (x:ℂ) + (t:ℂ)*D
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hm : MapsTo γ (Icc (0:ℝ) 1) s := fun t h => hx t h
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    isCompact_Icc).mp (ht.comp γ hm hγ.continuousOn)
  have he : ∀ᶠ i in l, ContinuousOn (F i ∘ γ) (Icc (0:ℝ) 1) :=
    ha.mono fun _ h => h.comp hγ.continuousOn hm
  have hf := (hu.continuousOn he.frequently).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)] with i hi hε'
  rw [dist_comm,dist_eq_norm]
  change ‖(∫ t in (0:ℝ)..1, (f ∘ γ) t) - ∫ t in (0:ℝ)..1, (F i ∘ γ) t‖ < ε
  rw [← intervalIntegral.integral_sub hf (hi.intervalIntegrable_of_Icc zero_le_one)]
  refine (norm_tilted_le (f := f - F i) (D := D) (x := x) ?_).trans_lt (half_lt_self hε)
  intro t ht'
  exact (dist_eq_norm _ _).symm.trans_le (hε' t ht').le

end TetrationEnergy.Single.Rate
