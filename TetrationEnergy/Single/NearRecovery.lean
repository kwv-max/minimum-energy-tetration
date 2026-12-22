import TetrationEnergy.Single.Rate.Near.Uniform

/-! Uniform quantitative stability for the original Sobolev problem.
All upper bounds are chosen before the function g at a given order. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L M : ℝ} {K : Set ℝ}

theorem near_trial_bound (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j g (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * (k:ℝ)^(-Rate.exponent L) := by
  obtain ⟨C,hC,hb⟩ := original_near_rate hl hM j
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with k hh hk
  simpa only [trial_iff (certificate_of_base hl).root.Lpos hk,energyAt_eq hk] using hh

theorem near_trial_recovery (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M) :
    ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) → Recovers L k g := by
  obtain ⟨C,hC,hb⟩ := near_trial_bound hl hM 0
  obtain ⟨a,b,hv⟩ := (kneser_spec hl).speed_bounds hl
  have hp : 0 < Rate.exponent L := by linarith [Rate.exponent_gt_six hl]
  have ht : Tendsto (fun k : ℕ => C * (k:ℝ)^(-Rate.exponent L)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  filter_upwards [hb,ht.eventually (gt_mem_nhds hv.pos),eventually_gt_atTop 0] with
    k hh he hk g hg hm
  apply hg.recovers (certificate_of_base hl).root.Lpos hk
  intro x hx
  have h : |g x - kneserSpeed L x| < a := by
    simpa only [iteratedDerivWithin_zero] using (hh g hg hm x hx).trans_lt he
  have hlower : a ≤ kneserSpeed L x := hv.lower x hx
  linarith only [(abs_lt.mp h).1,hlower]

/-- Speed, normalized time, inverse and global real height are compared
with the same constant, including every fixed order of derivatives. -/
theorem near_coordinate_bound (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M)
    (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ CoordinateBounds L j K g (C * (k:ℝ)^(-Rate.exponent L)) := by
  obtain ⟨C,hC,hb⟩ := Rate.uniform_coordinates hl hM j hK hs
  refine ⟨C,hC,eventually_order ?_⟩
  filter_upwards [hb,(tendsto_add_atTop_nat 1).eventually (near_trial_recovery hl hM)]
    with n hn hr g hg hm
  refine ⟨hr g hg hm,?_⟩
  have ha : AdmissibleFunction n L g :=
    (trial_iff (certificate_of_base hl).root.Lpos (Nat.succ_pos n)).mp hg
  simpa only [Rate.decay,Nat.cast_add,Nat.cast_one] using hn g ⟨ha,hm⟩

theorem least_coordinate_bound (hl : L = Real.log 2 ∨ L = 1)
    (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Least L k g →
      Recovers L k g ∧ CoordinateBounds L j K g (C * (k:ℝ)^(-Rate.exponent L)) := by
  obtain ⟨C,hC,h⟩ := near_coordinate_bound hl zero_le_one j hK hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with k hk hk' g hg
  exact hk g hg.1 (by rw [one_mul]; exact hg.2 _ (minimumAt_least
    (certificate_of_base hl).root.Lpos hk').1)

/-- A common constant controls the complete Cᴶ error, for all four
coordinates at once and all competitors at that order. -/
theorem near_full_bound (hl : L = Real.log 2 ∨ L = 1) (hM : 0 ≤ M)
    (J : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J, CoordinateBounds L j K g (C * (k:ℝ)^(-Rate.exponent L)) := by
  induction J with
  | zero =>
    obtain ⟨C,hC,hb⟩ := near_coordinate_bound hl hM 0 hK hs
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_gt_atTop 0,hb] with k hk h
    refine ⟨hk,fun g hg he => ⟨(h g hg he).1,fun j hj => ?_⟩⟩
    rw [Nat.eq_zero_of_le_zero hj]
    exact (h g hg he).2
  | succ J ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := near_coordinate_bound hl hM (J+1) hK hs
    refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
    filter_upwards [eventually_gt_atTop (J+1),ha,hb] with k hk h₁ h₂
    refine ⟨hk,fun g hg he => ⟨(h₂ g hg he).1,fun j hj => ?_⟩⟩
    have hp : 0 ≤ (k:ℝ)^(-Rate.exponent L) := by positivity
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact (h₂ g hg he).2.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
    exact ((h₁.2 g hg he).2 j (Nat.le_of_lt_succ h)).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

end TetrationEnergy.Single
