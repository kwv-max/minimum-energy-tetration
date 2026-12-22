import TetrationEnergy.Single.Problem
import TetrationEnergy.Single.Kneser.TowerLaws
import TetrationEnergy.Single.NearRecovery

/-!
# Single-order energy and Kneser tetration

Read `Problem.lean` for the variational definitions. The integer k
below is the order of differentiation in the objective itself.
`Results` lists conclusions. The two closed theorems at the bottom
construct this entire list without taking any analytic data as input.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology

variable {L M : ℝ} {F : ℕ → ℝ → ℝ}

theorem least_sequence (hl : L = Real.log 2 ∨ L = 1)
    (hf : ∀ᶠ k in atTop, Least L k (F k)) :
    ∀ᶠ k in atTop, MinimizingFunction (k-1) L (F k) := by
  filter_upwards [hf,eventually_gt_atTop 0] with k h hk
  exact (least_iff (certificate_of_base hl).root.Lpos hk).mp h

/-- The speed convergence statement in the original indexing. -/
theorem least_uniform (hl : L = Real.log 2 ∨ L = 1)
    (hf : ∀ᶠ k in atTop, Least L k (F k)) :
    TendstoUniformlyOn F (fun x => deriv (kneser L) 0 / deriv (kneser L) x)
      atTop (Icc 0 1) :=
  original_uniform hl (least_sequence hl hf)

/-- The canonical choice minimizes the literal energy in every positive order. -/
theorem minimumAt_uniform (hl : L = Real.log 2 ∨ L = 1) :
    TendstoUniformlyOn (minimumAt L) (kneserSpeed L) atTop (Icc 0 1) :=
  least_uniform hl ((eventually_gt_atTop 0).mono fun _ hk =>
    minimumAt_least (certificate_of_base hl).root.Lpos hk)

/-- Convenient conservative powers in the literal differentiation order k. -/
theorem minimumAt_rate_two (j : ℕ) :
    AtRate 9.16828 (fun k => iteratedDerivWithin j (minimumAt (Real.log 2) k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed (Real.log 2)) (Icc 0 1)) (Icc 0 1) :=
  AtRate.of_succ (Rate.minimum_rate_two j)

theorem minimumAt_rate_e (j : ℕ) :
    AtRate 6.89390 (fun k => iteratedDerivWithin j (minimumAt 1 k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed 1) (Icc 0 1)) (Icc 0 1) :=
  AtRate.of_succ (Rate.minimum_rate_e j)

theorem least_tower_uniform (hl : L = Real.log 2 ∨ L = 1)
    (hf : ∀ᶠ k in atTop, Least L k (F k)) (j : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    TendstoUniformlyOn (fun k x => Complex.ofReal (iteratedDeriv j (recoveredTower L (F k)) x))
      (fun x : ℝ => iteratedDeriv j (kneserTower L) x) atTop K := by
  obtain ⟨C,_,hb⟩ := least_coordinate_bound hl j hK hs
  have hp : 0 < Rate.exponent L := by linarith [Rate.exponent_gt_six hl]
  have ht : Tendsto (fun k : ℕ => C * (k:ℝ)^(-Rate.exponent L)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hf,hb,ht.eventually (gt_mem_nhds hε)] with k hk hn he x hx
  rw [dist_comm,dist_eq_norm]
  exact ((hn _ hk).2.tower _ hx).trans_lt he

structure Results (L : ℝ) : Prop where
  polynomial : ∀ k : ℕ, 0 < k → ∃! p : Polynomial ℝ,
    p.natDegree ≤ 2*k-1 ∧ Least L k (fun x => p.eval x) ∧
      ∀ f, Least L k f ↔ EqOn f (fun x => p.eval x) (Icc 0 1)
  minimum : ∀ k : ℕ, 0 < k → Least L k (minimumAt L k)
  abel : IsKneserReal L (kneser L)
  complex : IsKneserTower L (kneserTower L)
  laws : KneserLaws L
  identification : ∀ x ∈ Icc (0:ℝ) 1, Complex.ofReal (kneserSpeed L x) =
    deriv (kneserTower L) ↑(kneser L x) / deriv (kneserTower L) (-1)
  convergence : TendstoUniformlyOn (minimumAt L) (kneserSpeed L) atTop (Icc 0 1)
  exponent : 6 < Rate.exponent L
  range : (L = Real.log 2 → Rate.exponent L ∈ Ioo 9.1682848695 9.1682848728) ∧
    (L = 1 → Rate.exponent L ∈ Ioo 6.8939014395 6.8939014408)
  near : ∀ M : ℝ, 0 ≤ M → ∀ j : ℕ,
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      ∀ x ∈ Icc (0:ℝ) 1, |iteratedDerivWithin j g (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * (k:ℝ)^(-Rate.exponent L)
  coordinates : ∀ M : ℝ, 0 ≤ M → ∀ J : ℕ, ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (-2) →
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J, CoordinateBounds L j K g (C * (k:ℝ)^(-Rate.exponent L))
  jets : ∀ F : ℕ → ℝ → ℝ, (∀ᶠ k in atTop, Least L k (F k)) → ∀ j : ℕ,
    AtRate (Rate.exponent L) (fun k => iteratedDerivWithin j (F k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) (Icc 0 1)
  abelJets : ∀ F : ℕ → ℝ → ℝ, (∀ᶠ k in atTop, Least L k (F k)) → ∀ j : ℕ,
    AtRate (Rate.exponent L) (fun k => iteratedDerivWithin j (recoveredAbel (F k)) (Icc 0 1))
      (iteratedDerivWithin j (kneser L) (Icc 0 1)) (Icc 0 1)
  inverseJets : ∀ F : ℕ → ℝ → ℝ, (∀ᶠ k in atTop, Least L k (F k)) → ∀ j : ℕ,
    AtRate (Rate.exponent L) (fun k => iteratedDerivWithin j (recoveredInverse (F k)) (Icc (-1) 0))
      (iteratedDerivWithin j (kneserInverse L) (Icc (-1) 0)) (Icc (-1) 0)
  recovery : ∀ᶠ k in atTop, ∀ g, Least L k g → Recovers L k g
  smooth : ∀ F : ℕ → ℝ → ℝ, (∀ᶠ k in atTop, Least L k (F k)) →
    ∀ᶠ k in atTop, HeightSolution L (heightExtension L (recoveredInverse (F k))) ∧
      ContDiffOn ℝ k (heightExtension L (recoveredInverse (F k))) (Ioi (-2))
  heights : ∀ F : ℕ → ℝ → ℝ, (∀ᶠ k in atTop, Least L k (F k)) → ∀ j : ℕ,
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi (-2) →
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ x ∈ K,
      ‖Complex.ofReal (iteratedDeriv j (heightExtension L (recoveredInverse (F k))) x) -
        iteratedDeriv j (kneserTower L) x‖ ≤ C * (k:ℝ)^(-Rate.exponent L)

theorem single_order (hl : L = Real.log 2 ∨ L = 1) : Results L where
  polynomial _ hk := least_polynomial (certificate_of_base hl).root.Lpos hk
  minimum _ hk := minimumAt_least (certificate_of_base hl).root.Lpos hk
  abel := kneser_spec hl
  complex := kneserTower_spec hl
  laws := kneser_laws hl
  identification _ hx := kneserSpeed_tower hl hx
  convergence := minimumAt_uniform hl
  exponent := Rate.exponent_gt_six hl
  range := ⟨fun h => h.symm ▸ Rate.exponent_two,fun h => h.symm ▸ Rate.exponent_e⟩
  near _ hm := near_trial_bound hl hm
  coordinates _ hm J _ hK hs := near_full_bound hl hm J hK hs
  jets _ hf := original_speed_rate hl (least_sequence hl hf)
  abelJets _ hf := original_abel_rate hl (least_sequence hl hf)
  inverseJets _ hf := original_inverse_rate hl (least_sequence hl hf)
  recovery := by
    obtain ⟨_,_,h⟩ := least_coordinate_bound hl 0 isCompact_empty (empty_subset _)
    exact h.mono fun _ hn _ hg => (hn _ hg).1
  smooth _ hf := original_height_smooth hl (least_sequence hl hf)
  heights _ hf j _ hK hs := original_tower_rate hl (least_sequence hl hf) j hK hs

theorem single_order_two : Results (Real.log 2) := single_order (Or.inl rfl)

theorem single_order_e : Results 1 := single_order (Or.inr rfl)

end TetrationEnergy.Single
