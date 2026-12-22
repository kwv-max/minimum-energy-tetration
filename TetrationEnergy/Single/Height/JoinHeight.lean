import TetrationEnergy.Single.Height.Join
import TetrationEnergy.Single.Height.HeightsSolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Propagation of smoothness in the height variable

The equation relates germs at heights one unit apart. Its logarithmic
inverse is analytic because the value at the upper height is positive.
It therefore suffices to join the two germs at height zero.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.HeightSolution
open Set Filter Topology
open scoped ContDiff

variable {T : ℝ → ℝ} {L : ℝ} {x : ℝ} {n : ℕ∞ω} {k : ℕ}

/-- The functional equation is invertible on germs for each height above −2. -/
theorem contDiffAt_step_iff (s : HeightSolution L T) (hL : 0 < L) (hx : -2 < x) :
    ContDiffAt ℝ n T (x + 1) ↔ ContDiffAt ℝ n T x := by
  constructor
  · intro h
    have hc : ContDiffAt ℝ n (fun y => T (y + 1)) x :=
      h.comp x (contDiffAt_id.add contDiffAt_const)
    have hp : T (x + 1) ≠ 0 := by rw [s.step x hx]; exact (Real.exp_pos _).ne'
    apply ((hc.log hp).div_const L).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [s.step y hy, Real.log_exp, mul_div_cancel_left₀ _ hL.ne']
  · intro h
    have hc : ContDiffAt ℝ n (fun y => T (y - 1)) (x + 1) := by
      have h' : ContDiffAt ℝ n T (x + 1 - 1) := by rwa [add_sub_cancel_right]
      exact h'.comp (x + 1) (contDiffAt_id.sub contDiffAt_const)
    apply ((contDiffAt_const (c := L)).mul hc).exp.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (by linarith : -1 < x + 1)] with y hy
    rw [← s.step (y - 1) (by linarith), sub_add_cancel]

/-- A single half-open unit interval covers every height by iteration.
The order can also be infinite or analytic. -/
theorem contDiffAt_of_Ioc (s : HeightSolution L T) (hL : 0 < L)
    (hi : ∀ x ∈ Ioc (-1:ℝ) 0, ContDiffAt ℝ n T x) :
    ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ n T x := by
  have reach (m : ℕ) : ∀ y ∈ Ioc (-2:ℝ) m, ContDiffAt ℝ n T y := by
    induction m with
    | zero =>
      rw [Nat.cast_zero]
      intro y hy
      rcases le_or_gt y (-1) with h|h
      · exact (s.contDiffAt_step_iff hL hy.1).mp
          (hi (y + 1) ⟨by linarith only [hy.1],by linarith only [h]⟩)
      · exact hi y ⟨h,hy.2⟩
    | succ m ih =>
      rw [Nat.cast_succ]
      intro y hy
      rcases le_or_gt y (m:ℝ) with h|h
      · exact ih y ⟨hy.1,h⟩
      · have ht : -2 < y - 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        simpa only [sub_add_cancel] using (s.contDiffAt_step_iff hL ht).mpr
          (ih (y - 1) ⟨ht,by linarith only [hy.2]⟩)
  exact fun y hy => reach ⌈y⌉₊ y ⟨hy,Nat.le_ceil _⟩

private theorem of_origin (s : HeightSolution L T) (hL : 0 < L)
    (hi : ∀ x ∈ Ioo (-1:ℝ) 0, AnalyticAt ℝ T x) (hz : ContDiffAt ℝ n T 0) :
    ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ n T x := by
  apply s.contDiffAt_of_Ioc hL
  intro y hy
  rcases hy.2.eq_or_lt with h|h
  · exact h.symm ▸ hz
  · exact (hi y ⟨hy.1,h⟩).contDiffAt

/-- Smoothness of order `k` at zero propagates through the entire domain. -/
theorem contDiffAt (s : HeightSolution L T) (hL : 0 < L)
    (hi : ∀ x ∈ Ioo (-1:ℝ) 0, AnalyticAt ℝ T x) (hz : ContDiffAt ℝ k T 0) :
    ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ k T x :=
  s.of_origin hL hi hz

/-- Analyticity at zero propagates through the entire domain. -/
theorem analyticAt (s : HeightSolution L T) (hL : 0 < L)
    (hi : ∀ x ∈ Ioo (-1:ℝ) 0, AnalyticAt ℝ T x) (hz : AnalyticAt ℝ T 0) :
    ∀ x ∈ Ioi (-2:ℝ), AnalyticAt ℝ T x :=
  fun y hy => (s.of_origin (n := ω) hL hi hz.contDiffAt y hy).analyticAt

end TetrationEnergy.Single.HeightSolution
