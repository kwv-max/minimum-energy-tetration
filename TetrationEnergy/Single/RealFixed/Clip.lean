import TetrationEnergy.Single.RealFixed.Columns

/-! Cubic loss after clipping the contribution of the exit states. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L : ℝ} (b : Param L)

def exitMass (t : ℝ) (k j : ℕ) := 1-∑ i ∈ range k, col t j i
def cut (t : ℝ) (k j : ℕ) :=
  (∑ i ∈ range k, (i:ℝ)^3 * col t j i) + (k:ℝ)^3 * exitMass t k j

theorem Param.exit_nn (k j : ℕ) : 0 ≤ exitMass b.t k j :=
  HasSum.nonneg (fun _ => b.col_nonneg _ _) ((hasSum_nat_add_iff' k).mpr (b.col_sum j))

theorem Param.exit_le (k j : ℕ) : exitMass b.t k j ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => b.col_nonneg _ _)

theorem Param.col_partial (k j : ℕ) : ∑ i ∈ range k, col b.t j i ≤ 1 :=
  sub_nonneg.mp (b.exit_nn k j)

theorem Param.cut_le (k j : ℕ) : cut b.t k j ≤ cube b.t j := by
  have h := ((hasSum_nat_add_iff' k).mpr (b.col_sum j)).mul_left ((k:ℝ)^3)
  have g := ((hasSum_nat_add_iff' k).mpr (b.cube_sum j))
  unfold cut exitMass
  rw [add_comm,← le_sub_iff_add_le]
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_add_left _ _)) 3)
    (b.col_nonneg _ _)) h g

theorem Param.cut_top (k j : ℕ) : cut b.t k j ≤ (k:ℝ)^2 * first b.t j := by
  have h := ((hasSum_nat_add_iff' k).mpr (b.col_sum j)).mul_left ((k:ℝ)^3)
  have g := ((hasSum_nat_add_iff' k).mpr (b.first_sum j)).mul_left ((k:ℝ)^2)
  have h₁ : (k:ℝ)^3 * exitMass b.t k j ≤
      (k:ℝ)^2 * (first b.t j - ∑ i ∈ range k,(i:ℝ)*col b.t j i) := by
    refine hasSum_le (fun i => ?_) h g
    rw [← mul_assoc,show (k:ℝ)^3 = (k:ℝ)^2*k by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) (sq_nonneg _))
      (b.col_nonneg _ _)
  have h₂ : (∑ i ∈ range k,(i:ℝ)^3*col b.t j i) ≤
      (k:ℝ)^2 * ∑ i ∈ range k,(i:ℝ)*col b.t j i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc,show (i:ℝ)^3 = (i:ℝ)^2*i by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (mem_range.mp hi).le) 2) (by positivity)) (b.col_nonneg _ _)
  unfold cut
  linarith only [h₁,h₂]

def loss (t : ℝ) (k j : ℕ) := ((j:ℝ)+1)^3-cut t k j

theorem Param.loss_linear (k j : ℕ) : (j:ℝ)+1 ≤ loss b.t k j := by
  unfold loss
  linarith only [(b.cut_le k j).trans (b.cube_le j),Nat.cast_nonneg (α:=ℝ) j]

theorem Param.loss_last (n : ℕ) : ((n:ℝ)+1)^2 ≤ loss b.t (n+1) n := by
  have h := (b.cut_top (n+1) n).trans
    (mul_le_mul_of_nonneg_left (b.first_le n) (sq_nonneg _))
  push_cast at h
  unfold loss
  linarith only [h]

theorem Param.source_exit (k : ℕ) :
    (k:ℝ)^3 * |1-∑ i ∈ range k, source b.t i| ≤
    budget b.t - ∑ i ∈ range k, (i:ℝ)^3 * |source b.t i| := by
  have h := ((hasSum_nat_add_iff' k).mpr b.source_sum).mul_left ((k:ℝ)^3)
  have g := ((hasSum_nat_add_iff' k).mpr (source_budget b.t).hasSum)
  rw [← abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3), ← abs_mul, ← Real.norm_eq_abs]
  refine h.norm_le_of_bounded g (fun i => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)^3)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_add_left _ _)) 3) (abs_nonneg _)

end TetrationEnergy.Single.RealFixed
