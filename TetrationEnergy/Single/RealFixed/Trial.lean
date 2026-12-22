import TetrationEnergy.Single.RealFixed.Series
import TetrationEnergy.Single.Problem

/-! From the original kth-derivative integral and the actual one-sided jets to the uniform speed error. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Set Filter Topology
variable {L M : ℝ} {n k : ℕ} {g : ℝ → ℝ} (b : Param L)

theorem trial_pack (hL : 0 < L) (hM : 0 ≤ M)
    (hg : Trial L (n+1) g)
    (he : energyAt (n+1) g ≤ M * energyAt (n+1) (minimumAt L (n+1))) :
    ∃ d : Data n, Cap L (√M) d ∧ EqOn g d.value (Icc (0:ℝ) 1) := by
  have hk := Nat.succ_pos n
  have hg' : AdmissibleFunction n L g := (trial_iff hL hk).mp hg
  obtain ⟨u,hu,heq,he'⟩ := (admissible_iff_primal.mp hg').exists
  have hp : Trial L (n+1) (polyData n L).raw.value := by
    rw [trial_iff hL hk]
    exact ((polyData n L).raw.admissible_iff L).mpr
      ((raw_matches _ hL).mpr (((glued_iff hL _).mpr (poly_fits n hL)).2))
  have h := he.trans (mul_le_mul_of_nonneg_left ((minimumAt_least hL hk).2 _ hp) hM)
  rw [energyAt_eq hk,energyAt_eq hk,Nat.succ_sub_one,he',derivativeEnergy,← Primal.energy_integral,
    ← raw_pack u,raw_energy,raw_energy,mul_left_comm M] at h
  have he'' := le_of_mul_le_mul_left h (by positivity : (0:ℝ) < ((n+1).factorial:ℝ)^2)
  rw [Data.energy_eq (poly_fits n hL)] at he''
  have hc : u.pack.energy ≤ M * (lead n L)^2 := by
    simpa [polyData,lead] using he''
  refine ⟨u.pack,⟨(pack_fits _ hL).mpr hu,?_⟩,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM,sq_abs]
    exact hc
  · intro x hx
    rw [heq hx,← raw_value u.pack hx,raw_pack]

theorem Param.trial_rate (hM : 0 ≤ M) (hk : 0 < k) (hg : Trial L k g)
    (he : energyAt k g ≤ M * energyAt k (minimumAt L k)) :
    ∀ x ∈ Icc (0:ℝ) 1,
      |g x - b.speed x| ≤ errorConstant L b.t (√M) / k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨d,hd,heq⟩ := trial_pack b.Lpos hM hg he
  intro x hx
  rw [heq hx,Nat.cast_add_one]
  exact b.value_rate (sqrt_nonneg _) hd hx

theorem Param.min_rate (hk : 0 < k) :
    ∀ x ∈ Icc (0:ℝ) 1, |minimumAt L k x - b.speed x| ≤ errorConstant L b.t 1 / k := by
  simpa using b.trial_rate zero_le_one hk (minimumAt_least b.Lpos hk).1 (by simp)

theorem div_nat_zero (C : ℝ) : Tendsto (fun k : ℕ => C / k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem Param.trial_uniform (hM : 0 ≤ M) {v : ℕ → ℝ → ℝ}
    (hv : ∀ᶠ k in atTop, Trial L k (v k) ∧
      energyAt k (v k) ≤ M * energyAt k (minimumAt L k)) :
    TendstoUniformlyOn v b.speed atTop (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hv,eventually_gt_atTop 0,
    (div_nat_zero (errorConstant L b.t (√M))).eventually (gt_mem_nhds hε)] with k h hk h'
  intro x hx
  rw [dist_comm,Real.dist_eq]
  exact (b.trial_rate hM hk h.1 h.2 x hx).trans_lt h'

theorem Param.uniform :
    TendstoUniformlyOn (minimumAt L) b.speed atTop (Icc 0 1) := by
  apply b.trial_uniform zero_le_one
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact ⟨(minimumAt_least b.Lpos hk).1,by simp⟩

end TetrationEnergy.Single.RealFixed
