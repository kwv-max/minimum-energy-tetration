import TetrationEnergy.Single.RealFixed.Global

/-! The recovered analytic tower tends to the first fixed point as height tends to +∞. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real

open Set Welding Recover Filter Topology
variable {L a b h x : ℝ} (p : Param L) {v : ℝ → ℝ}

theorem Param.iter_conj (n : ℕ) (x : ℝ) :
    (step L)^[n] (exp p.t*x) = exp p.t * (p.F)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,p.rescale]; rfl

theorem Param.height_range (hv : Speed a b v) (hh : -1 ≤ h) :
    exp p.t * (p.F)^[⌈h⌉₊] 0 ≤ recoveredTower L v h ∧
      recoveredTower L v h < exp p.t := by
  have hc := height_cell hh
  have hi : h-⌈h⌉₊ ∈ Icc (-1:ℝ) 0 := ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hs := HeightSeed.of_speed hv
  rw [recoveredTower, heightExtension_forward L hs.neg_one hs.zero _ hc]
  let y := recoveredInverse v (h-⌈h⌉₊)
  have hy : y ∈ Icc (0:ℝ) 1 := (inverse_bijective hv).mapsTo hi
  have hz : y/exp p.t ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg hy.1 (exp_pos _).le,(div_lt_one (exp_pos _)).mpr (hy.2.trans_lt p.p_gt)⟩
  have he := p.iter_conj ⌈h⌉₊ (y/exp p.t)
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at he
  change _ ≤ (step L)^[⌈h⌉₊] y ∧ (step L)^[⌈h⌉₊] y < _
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_left ((p.F_strict.iterate _).monotone hz.1) (exp_pos _).le,
    mul_lt_of_lt_one_right (exp_pos _) (p.iter_mem hz _).2⟩

theorem Param.height_limit (hv : Speed a b v) :
    Tendsto (recoveredTower L v) atTop (𝓝 (exp p.t)) := by
  have hc : Tendsto (fun h : ℝ => ⌈h⌉₊) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k:ℝ)] with h hh
    exact Nat.cast_le.mp (hh.trans (Nat.le_ceil h))
  have ht := ((p.iter_tendsto (left_mem_Ico.mpr zero_lt_one)).comp hc).const_mul (exp p.t)
  rw [mul_one] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    ((eventually_ge_atTop (-1)).mono fun _ hh => (p.height_range hv hh).1)
    ((eventually_ge_atTop (-1)).mono fun _ hh => (p.height_range hv hh).2.le)

theorem Param.real_tower :
    HeightSolution L (recoveredTower L p.speed) ∧
    AnalyticOnNhd ℝ (recoveredTower L p.speed) (Ioi (-2)) ∧
    Tendsto (recoveredTower L p.speed) atTop (𝓝 (exp p.t)) := by
  obtain ⟨a,b,hv⟩ := speed_of_continuous p.speed_analytic.continuousOn p.unit_pos
  have hs := flowSeed_spec hv p.speed_analytic
  have he := heightExtension_congr p.Lpos (hs.seed hv) hs.same
  refine ⟨(HeightSeed.of_speed hv).solution p.Lpos,?_,p.height_limit hv⟩
  intro x hx
  exact (hs.analytic_extension hv p.Lpos p.speed_analytic p.germ _ hx).congr
    ((isOpen_Ioi.eventually_mem hx).mono fun y hy => he hy)

theorem Param.tower_uniform :
    TendstoUniformlyOn (fun k => recoveredTower L (minimumAt L k))
      (recoveredTower L p.speed) atTop (Ioi (-2)) := by
  obtain ⟨C,_,hc⟩ := p.global_bound zero_le_one
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hc,eventually_gt_atTop 0,
    (div_nat_zero C).eventually (gt_mem_nhds hε)] with k hk hk' h h' hh'
  rw [dist_comm,Real.dist_eq]
  exact ((hk _ (minimumAt_least p.Lpos hk').1 (by simp)).2 h' hh').trans_lt h

end TetrationEnergy.Single.RealFixed
