import TetrationEnergy.Single.RealFixed.Interpolation.Drift

/-! A summable bound for the residual shift in the logarithm of the adjacent length ratio. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x : ℝ} (p : Param L)

theorem Param.drift_finite (hx : x ∈ Ioo (0:ℝ) 1) {m n : ℕ} (h : n ≤ m) :
    |p.drift x m-p.drift x n| ≤ spanAt L n * (remaining L p.t n - remaining L p.t m) / 24 := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have h₁ := abs_sub_le (p.drift x (m+1)) (p.drift x m) (p.drift x n)
    have h₂ := mul_le_mul_of_nonneg_right (p.span_anti h) (p.span_pos m).le
    refine (h₁.trans (add_le_add (p.drift_step hx m) ih)).trans ?_
    rw [remaining_step L p.t m]
    linarith only [h₂]

theorem Param.odds_shift (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    |p.logOdds n x - (phaseWeight (piece p.t x) + remaining L p.t n/2)| ≤
      spanAt L n * remaining L p.t n / 24 := by
  have hd := ((p.drift_limit hx).sub_const (p.drift x n)).abs
  have hh := ((p.rem_limit.const_sub (remaining L p.t n)).const_mul (spanAt L n)).div_const 24
  have h := le_of_tendsto_of_tendsto hd hh ((eventually_ge_atTop n).mono fun _ hn =>
    p.drift_finite hx hn)
  rw [sub_zero,abs_sub_comm,drift,sub_right_comm,sub_sub] at h
  exact h

theorem Param.odds_dist {y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    4*|p.tower x-p.tower y| ≤ (node L 1-node L 0)*|p.logOdds n x-p.logOdds n y| := by
  have hp := (sub_pos.mpr (p.node_strict 0)).le
  rcases le_total y x with h|h
  · have he := p.real_tower.1.strict.monotoneOn (show -2 < y by linarith [hy.1])
      (show -2 < x by linarith [hx.1]) h
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (p.odds_order hy hx h n).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)
  · have he := p.real_tower.1.strict.monotoneOn (show -2 < x by linarith [hx.1])
      (show -2 < y by linarith [hy.1]) h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he),abs_sub_comm]
    exact (p.odds_order hx hy h n).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)

end TetrationEnergy.Single.RealFixed
