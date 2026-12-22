import TetrationEnergy.Single.RealFixed.Generating

/-! The low-order seam vanishes exactly. A uniform absolute sum controls its remaining terms. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Filter Topology
variable {L z : ℝ} (b : Param L)

def envelope (t : ℝ) (n : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  |source t i| + (∑ j ∈ range (n+1), col t j i * |v j|) + |unitRow v i|

def normBudget (t : ℝ) := (∑' i, |source t i|) + 1 + 2 * budget t

theorem Param.env_abs (n : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    |feed b.t n v i - unitRow v i| ≤ envelope b.t n v i := by
  unfold feed envelope
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add le_rfl ?_)) le_rfl)
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (b.col_nonneg j i)]

theorem Param.env_sum (n : ℕ) :
    ∃ C ≤ normBudget b.t, HasSum (envelope b.t n (coeffs L b.t n)) C := by
  let v := coeffs L b.t n
  let s := ∑ j ∈ range (n+1), |v j|
  have hs : s ≤ budget b.t := by
    refine le_trans ?_ (b.coeff_bound (b.poly_rows n))
    exact sum_le_sum fun j _ => le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₁ : HasSum (fun i => |source b.t i|) (∑' i, |source b.t i|) := by
    apply Summable.hasSum
    simpa only [Real.norm_eq_abs] using b.source_sum.summable.norm
  have h₂ : HasSum (fun i => ∑ j ∈ range (n+1), col b.t j i * |v j|) s := by
    simpa only [one_mul] using hasSum_sum (s:=range (n+1)) fun j _ =>
      (b.col_sum j).mul_right |v j|
  have h₃ : HasSum (fun i => |unitRow v i|) (s+1) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [unitRow,sum_range_one,abs_one,add_sub_cancel_right]
    apply hasSum_sum_of_ne_finset_zero (s:=range (n+1))
    intro j hj
    simp [v,coeffs,coord_out b.t (polyData n L) (show n < j from
      Nat.le_of_not_lt (mt mem_range.mpr hj))]
  exact ⟨_, by unfold normBudget; linarith only [hs], (h₁.add h₂).add h₃⟩

theorem Param.julia_error (n : ℕ) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    |(polyData n L).left (exp b.t*b.F z) / (b.t*b.F z) -
      (polyData n L).left (exp b.t*z)| ≤ normBudget b.t * z^(n+1) := by
  obtain ⟨C,hC,hs⟩ := b.env_sum n
  have h := (b.feed_eval (polyData n L) z).sub (b.unit_eval (polyData n L) z)
  rw [← Real.norm_eq_abs]
  refine (h.norm_le_of_bounded (hs.mul_right (z^(n+1))) fun i => ?_).trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg hz.1 _))
  rw [Real.norm_eq_abs,← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos (b.weight_pos _),
    abs_pow,abs_of_nonneg hz.1]
  by_cases hi : i < n+1
  · have he : unitRow (coord b.t (polyData n L)) i =
      feed b.t n (coord b.t (polyData n L)) i := b.poly_rows n i hi
    rw [he,sub_self,abs_zero,zero_div,zero_mul]
    exact mul_nonneg ((abs_nonneg _).trans (b.env_abs n _ i)) (pow_nonneg hz.1 _)
  · exact mul_le_mul ((div_le_self (abs_nonneg _) (b.weight_one _)).trans
      (b.env_abs n _ i)) (pow_le_pow_of_le_one hz.1 hz.2.le (le_of_not_gt hi))
        (pow_nonneg hz.1 _) ((abs_nonneg _).trans (b.env_abs n _ i))

theorem Param.julia (hz : z ∈ Set.Ico (0:ℝ) 1) :
    b.u (b.F z) = b.t * b.F z * b.u z := by
  have hp := mul_pos b.pos (b.F_pos z)
  have h := ((b.poly_tendsto (b.F_mem hz.2)).div_const (b.t*b.F z)).sub
    (b.poly_tendsto hz)
  have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 hz.2).mul_const z
  have h₁ : Tendsto (fun n : ℕ => normBudget b.t * z^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul,mul_zero] using h₀.const_mul (normBudget b.t)
  have he := le_of_tendsto_of_tendsto h.abs h₁ (Eventually.of_forall fun n =>
    b.julia_error n hz)
  rw [mul_comm (b.t*b.F z)]
  exact (div_eq_iff hp.ne').mp (sub_eq_zero.mp (abs_nonpos_iff.mp he))

end TetrationEnergy.Single.RealFixed
