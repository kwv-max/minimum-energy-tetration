import TetrationEnergy.Single.Problem
import TetrationEnergy.Single.Kneser.KneserLaws

/-! Positive orders k and a comparison with the true minimum only for large k. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L C : ℝ} {F : ℕ → ℝ → ℝ}

theorem original_near_jets (hl : L = Real.log 2 ∨ L = 1) (hc : 0 ≤ C)
    (hf : ∀ᶠ k in atTop, AdmissibleFunction (k-1) L (F k) ∧
      derivativeEnergy (k-1) (F k) ≤ C * derivativeEnergy (k-1) (minimumAt L k)) (j : ℕ) :
    TendstoUniformlyOn (fun k => iteratedDerivWithin j (F k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) atTop (Icc 0 1) := by
  classical
  let f := fun n => if AdmissibleFunction n L (F (n+1)) then F (n+1) else minimumSequence L n
  have hm := minimumSequence_minimizes (certificate_of_base hl).root.Lpos
  have ha (n : ℕ) : AdmissibleFunction n L (f n) := by
    unfold f
    split
    · assumption
    · exact (hm n).1
  have hb : ∀ᶠ n in atTop, f n = F (n+1) ∧ ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ (Real.sqrt C)^2 * derivativeEnergy n g := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hf] with n hn
    change AdmissibleFunction n L (F (n+1)) ∧
      derivativeEnergy n (F (n+1)) ≤ C * derivativeEnergy n (minimumSequence L n) at hn
    have he : f n = F (n+1) := if_pos hn.1
    refine ⟨he,fun g hg => ?_⟩
    rw [he,Real.sq_sqrt hc]
    exact hn.2.trans (mul_le_mul_of_nonneg_left ((hm n).2 g hg) hc)
  have ht := (kneser_spec hl).near_jets hl f ha (Real.sqrt_nonneg C) (hb.mono fun _ h => h.2) j
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.and (Metric.tendstoUniformlyOn_iff.mp ht ε hε))
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨⟨he,_⟩,hn⟩ := hN n (by omega)
  rw [he] at hn
  exact hn

theorem original_jets (hl : L = Real.log 2 ∨ L = 1)
    (hf : ∀ᶠ k in atTop, MinimizingFunction (k-1) L (F k)) (j : ℕ) :
    TendstoUniformlyOn (fun k => iteratedDerivWithin j (F k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) atTop (Icc 0 1) := by
  apply original_near_jets hl zero_le_one _ j
  filter_upwards [hf] with k hk
  exact ⟨hk.1,by rw [one_mul]; exact hk.2 _ (minimumSequence_minimizes
    (certificate_of_base hl).root.Lpos _).1⟩

theorem original_uniform (hl : L = Real.log 2 ∨ L = 1)
    (hf : ∀ᶠ k in atTop, MinimizingFunction (k-1) L (F k)) :
    TendstoUniformlyOn F (kneserSpeed L) atTop (Icc 0 1) := by
  simpa only [iteratedDerivWithin_zero] using original_jets hl hf 0

end TetrationEnergy.Single
