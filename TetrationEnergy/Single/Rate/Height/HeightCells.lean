import TetrationEnergy.Single.Rate.Height.HeightCellsBase

/-! Propagation of derivative estimates through the height recurrence. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding

variable {s L : ℝ} {T : ℕ → ℝ → ℝ} {t : ℝ → ℝ}

theorem height_forward_rate (L : ℝ) (ht : AllRates s T t (Icc (-1) 0)) (n : ℕ) :
    AllRates s (fun i x => (fun y : ℝ => Real.exp (L*y))^[n] (T i (x-n)))
      (fun x => (fun y : ℝ => Real.exp (L*y))^[n] (t (x-n))) (Icc ((n:ℝ)-1) n) := by
  let g (y : ℝ) := Real.exp (L*y)
  have hg : AnalyticOnNhd ℝ g univ := fun _ _ => by unfold g; fun_prop
  have hg' (m : ℕ) : AnalyticOnNhd ℝ g^[m] univ := by
    induction m with
    | zero => exact analyticOnNhd_id
    | succ m ih =>
      rw [Function.iterate_succ]
      exact ih.comp hg (mapsTo_univ _ _)
  have hu : AnalyticOnNhd ℝ (fun x : ℝ => x-n) (Icc ((n:ℝ)-1) n) :=
    fun _ _ => by fun_prop
  have hm : MapsTo (fun x : ℝ => x-n) (Icc ((n:ℝ)-1) n) (Icc (-1) 0) :=
    fun _ hx => ⟨by linarith only [hx.1],sub_nonpos.mpr hx.2⟩
  have hf := ht.comp (AllRates.const (ht 0).pos hu) isCompact_Icc hm
    (Eventually.of_forall fun _ => hm)
  exact (AllRates.const (ht 0).pos (hg' n)).comp hf
    isCompact_Icc (mapsTo_univ _ _) (Eventually.of_forall fun _ => mapsTo_univ _ _)

theorem height_backward_rate (hL : 0 < L) (hs : HeightSeed t)
    (hS : ∀ᶠ i in atTop, HeightSeed (T i)) (ht : AllRates s T t (Icc (-1) 0))
    {a : ℝ} (ha : -2 < a) :
    AllRates s (fun i x => Real.log (T i (x+1)) / L) (fun x => Real.log (t (x+1)) / L)
      (Icc a (-1)) := by
  have hg : AnalyticOnNhd ℝ (fun y => Real.log y / L) (Ioi (0:ℝ)) :=
    fun _ hy => (analyticAt_log hy).div analyticAt_const hL.ne'
  have hu : AnalyticOnNhd ℝ (fun x : ℝ => x+1) (Icc a (-1)) := fun _ _ => by fun_prop
  have hm : MapsTo (fun x : ℝ => x+1) (Icc a (-1)) (Ioc (-1) 0) :=
    fun _ hx => ⟨by linarith only [ha,hx.1],by linarith only [hx.2]⟩
  have hm' := hm.mono_right Ioc_subset_Icc_self
  have hf := ht.comp (AllRates.const (ht 0).pos hu) isCompact_Icc hm'
    (Eventually.of_forall fun _ => hm')
  exact (AllRates.const (ht 0).pos hg).comp hf
    isCompact_Icc (fun _ hx => hs.pos _ (hm hx)) (hS.mono fun _ h _ hx => h.pos _ (hm hx))

/-- The derivative estimates on [−1,0] extend with the same exponent to
each compact subset of (−2,∞), including integer heights where the
joined functions are differentiable through the requested order. -/
theorem height_jets_of_rate (hL : 0 < L) (hs : HeightSeed t)
    (hS : ∀ᶠ i in atTop, HeightSeed (T i)) (ht : AllRates s T t (Icc (-1) 0)) (j : ℕ)
    (hu : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T i)) x)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioi (-2)) :
    UniformRate s (fun i => iteratedDeriv j (heightExtension L (T i)))
      (iteratedDeriv j (heightExtension L t)) K :=
  height_jets_of_cell_rates hs hS (fun _ ha => height_backward_rate hL hs hS ht ha)
    (height_forward_rate L ht) j hu hv hK hsub

end TetrationEnergy.Single.Rate
