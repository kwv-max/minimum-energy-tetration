import TetrationEnergy.Single.RealFixed.Recovery

/-! A base-only statement, with no Kneser, regularity, or stability hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real

open Set Filter Topology
variable {L : ℝ} (b : Param L)

/-- The energy is the integral of the square of the kth derivative alone.
The same estimate applies to every trial below the energy cap. -/
structure Results (L p : ℝ) (H : ℝ → ℝ) : Prop where
  first : IsLeast {x : ℝ | exp (L*x) = x} p
  range : 1 < p ∧ p ≤ exp 1
  regular : Regular L p H
  unique : ∀ h, Regular L p h → EqOn h H (Icc 0 p)
  positive : ∀ x ∈ Ico (0:ℝ) p, 0 < H x
  stop : H p = 0
  analytic : AnalyticOnNhd ℝ H (Ioo (-p) p)
  velocity : TendstoUniformlyOn (minimumAt L) H atTop (Icc 0 1)
  tower : HeightSolution L (recoveredTower L H)
  height_analytic : AnalyticOnNhd ℝ (recoveredTower L H) (Ioi (-2))
  height_limit : Tendsto (recoveredTower L H) atTop (𝓝 p)
  heights : TendstoUniformlyOn (fun k => recoveredTower L (minimumAt L k))
    (recoveredTower L H) atTop (Ioi (-2))
  velocity_error : ∀ M : ℝ, 0 ≤ M → ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k →
    ∀ g, Trial L k g → energyAt k g ≤ M * energyAt k (minimumAt L k) →
    ∀ x ∈ Icc (0:ℝ) 1, |g x - H x| ≤ C/k
  height_error : ∀ M : ℝ, 0 ≤ M → ∃ C > (0:ℝ), ∀ᶠ k in atTop,
    ∀ g, Trial L k g → energyAt k g ≤ M * energyAt k (minimumAt L k) →
    Recovers L k g ∧ ∀ h ∈ Ioi (-2:ℝ), |recoveredTower L g h - recoveredTower L H h| ≤ C/k
  jets : ∀ M : ℝ, 0 ≤ M → ∀ J : ℕ,
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J, Bounds L H j (Ioi (-2)) g (C/k)

theorem Param.result : Results L (exp b.t) b.speed := by
  obtain ⟨ht,ha,hlim⟩ := b.real_tower
  refine ⟨⟨b.p_fixed,?_⟩,⟨b.p_gt,exp_le_exp.mpr b.small⟩,b.speed_regular,
    fun _ h => b.speed_unique h,fun _ h => b.speed_pos h,b.speed_tip,
    fun _ hx => b.speed_analytic_at (abs_lt.mpr hx),b.uniform,ht,ha,hlim,b.tower_uniform,
    ?_,fun _ h => b.global_bound h,?_⟩
  · intro x hx
    exact le_of_not_gt fun h => (b.before h).ne
      (show exp (L*x) = x from hx).symm
  · intro M hM
    refine ⟨|errorConstant L b.t (√M)|+1,by positivity,fun k hk g hg he x hx => ?_⟩
    exact (b.trial_rate hM hk hg he x hx).trans (div_le_div_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  · intro M hM J
    simpa only [Real.rpow_neg_one,div_eq_mul_inv] using b.full_bound hM J (Set.Subset.rfl : Ioi (-2:ℝ) ⊆ Ioi (-2))

theorem real_fixed_interval {a : ℝ} (ha : 1 < a) (hb : a ≤ exp (1 / exp 1)) :
    ∃ p H, Results (log a) p H := by
  have hu : log a ≤ 1 / exp 1 := (Real.log_le_iff_le_exp (zero_lt_one.trans ha)).mpr hb
  obtain ⟨p⟩ := param_of_le (Real.log_pos ha) hu
  exact ⟨_,_,p.result⟩

theorem real_fixed_critical :
    ∃ H, Results (log (exp (1/exp 1))) (exp 1) H := by
  rw [Real.log_exp]
  let p : Param (1/exp 1) := ⟨1,zero_lt_one,le_rfl,
    div_mul_cancel₀ _ (exp_pos 1).ne'⟩
  exact ⟨p.speed,p.result⟩

theorem real_fixed_sqrt_two :
    ∃ H, Results (log (√2)) 2 H := by
  have he : exp (log 2) = 2 := exp_log (by norm_num)
  let p : Param (log (√2)) := ⟨log 2,Real.log_pos (by norm_num),by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)],by
    rw [Real.log_sqrt (by norm_num),he]; ring⟩
  refine ⟨p.speed,?_⟩
  have h := p.result
  rwa [show exp p.t = 2 from he] at h

end TetrationEnergy.Single.RealFixed
