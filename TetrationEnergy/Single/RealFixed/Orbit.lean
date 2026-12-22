import TetrationEnergy.Single.RealFixed.Julia

/-! Convexity of the normalized exponential and convergence of every orbit below the first fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Filter Topology Set
variable {L x y : ℝ} (b : Param L)

theorem Param.F_strict : StrictMono b.F :=
  fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) b.pos)

theorem Param.F_cont : Continuous b.F := by unfold Param.F; fun_prop

theorem Param.F_growth (hx : x < 1) : x < b.F x := by
  have h : b.t * (x-1) < 0 := mul_neg_of_pos_of_neg b.pos (sub_neg.mpr hx)
  refine lt_of_le_of_lt ?_ (add_one_lt_exp h.ne)
  linarith only [mul_le_mul_of_nonpos_right b.small (sub_nonpos.mpr hx.le)]

theorem Param.F_secant (x y : ℝ) : b.F y - b.F x ≤ b.t * b.F y * (y-x) := by
  have he : b.F x = b.F y * exp (b.t * (x-y)) := by
    unfold Param.F
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (b.t*(x-y))) (b.F_pos y).le]

theorem Param.iter_mem (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) :
    (b.F)^[n] x ∈ Ico (0:ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact b.F_mem ih.2

theorem Param.iter_tendsto (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => (b.F)^[n] x) atTop (𝓝 1) := by
  let v (n : ℕ) := (b.F)^[n] x
  have hh : Monotone v := by
    refine monotone_nat_of_le_succ fun n => ?_
    unfold v
    rw [Function.iterate_succ_apply']
    exact (b.F_growth (b.iter_mem hx n).2).le
  have hb : ∀ n, v n ≤ 1 := fun n => (b.iter_mem hx n).2.le
  have ht := tendsto_atTop_ciSup hh ⟨1,forall_mem_range.mpr hb⟩
  have he : b.F (⨆ i, v i) = ⨆ i, v i := by
    refine tendsto_nhds_unique ((b.F_cont.tendsto _).comp ht) ?_
    have h := (tendsto_add_atTop_iff_nat 1).mpr ht
    simpa only [Function.comp_def,v,Function.iterate_succ_apply'] using h
  have heq : (⨆ i, v i) = 1 := (ciSup_le hb).eq_of_not_lt fun h =>
    (b.F_growth h).ne he.symm
  rwa [heq] at ht

def Law (b : Param L) (h : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ico (0:ℝ) 1, h (b.F x) = b.t * b.F x * h x

theorem Param.orbit_sign {h : ℝ → ℝ} (hh : Law b h) (hx : x ∈ Ico (0:ℝ) 1)
    (n : ℕ) : (0 < h ((b.F)^[n] x) ↔ 0 < h x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',hh _ (b.iter_mem hx n),
      mul_pos_iff_of_pos_left (mul_pos b.pos (b.F_pos _)),ih]

theorem Param.orbit_bound {h : ℝ → ℝ} (hh : Law b h) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hp : 0 < h y) (n : ℕ) :
    h y * ((b.F)^[n] y - (b.F)^[n] x) ≤ h ((b.F)^[n] y) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact mul_le_of_le_one_right hp.le (by linarith [hx.1,hy.2])
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      hh _ (b.iter_mem hy n)]
    refine (mul_le_mul_of_nonneg_left (b.F_secant _ _) hp.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih (mul_pos b.pos (b.F_pos _)).le

end TetrationEnergy.Single.RealFixed
