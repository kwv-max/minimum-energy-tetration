import TetrationEnergy.Single.RealFixed.HeightLimit

/-! The disk of radius p is invariant for complex exponentiation, uniformly in the iterate. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set
variable {L : ℝ} (p : Param L)

def cStep (L : ℝ) (z : ℂ) := Complex.exp (L*z)

theorem cStep_real (L x : ℝ) (m : ℕ) :
    (cStep L)^[m] x = (((step L)^[m] x : ℝ) : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [step,cStep]

theorem Param.cStep_bound {z : ℂ} (hz : ‖z‖ ≤ exp p.t) (m : ℕ) :
    ‖(cStep L)^[m] z‖ ≤ exp p.t := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [Function.iterate_succ_apply',cStep,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact p.step_mem ((Complex.re_le_norm _).trans ih)

theorem iter_analytic (L : ℝ) (m : ℕ) :
    AnalyticOnNhd ℝ (step L)^[m] Set.univ := by
  induction m with
  | zero => exact analyticOnNhd_id
  | succ m ih =>
    rw [Function.iterate_succ]
    exact ih.comp (fun _ _ => by unfold step; fun_prop) (mapsTo_univ _ _)

include p in
theorem Param.iter_bounds (j : ℕ) :
    ∃ B > (0:ℝ), ∀ m : ℕ, ∀ y ∈ Icc (0:ℝ) 1, |iteratedDeriv j (step L)^[m] y| ≤ B := by
  have hw := p.width_pos
  refine ⟨j.factorial * exp p.t / width p.t ^ j,by positivity,fun m y hy => ?_⟩
  have hd (n : ℕ) : Differentiable ℂ (cStep L)^[n] := by
    induction n with
    | zero => exact differentiable_id
    | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp (by unfold cStep; fun_prop)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hw
    ((hd m).differentiableOn.diffContOnCl_ball (Set.subset_univ _))
    (fun z hz => p.cStep_bound ((div_lt_one (exp_pos _)).mp
      ((p.tube hy (Metric.sphere_subset_closedBall hz)).trans_lt p.fraction_lt)).le m)
  have he := real_interval_jet isOpen_univ (mapsTo_univ _ _) (hd m).differentiableOn
    (g:=(step L)^[m]) (fun x _ => by rw [cStep_real,Complex.ofReal_re]) j hy
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (iter_analytic L m y trivial).contDiffAt hy,he]
  exact (Complex.abs_re_le_norm _).trans hc

end TetrationEnergy.Single.RealFixed
