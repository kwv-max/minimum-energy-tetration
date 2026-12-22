import TetrationEnergy.Single.RealFixed.Estimates

/-! Limit coefficients, including the first absolute moment at the parabolic endpoint. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Filter Topology
variable {L R : ℝ} (b : Param L) {n : ℕ} {d : Data n}

theorem div_order_zero (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n+1:ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C

theorem Param.coeff_exists (j : ℕ) :
    ∃ z, Tendsto (fun n => coeffs L b.t n j) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have h0 := div_order_zero (((j:ℝ)+2)^2 * cost L b.t 1)
  obtain ⟨N,hN⟩ := ((h0.eventually (gt_mem_nhds hε))).exists
  refine ⟨N,fun m hm => ?_⟩
  change ((j:ℝ)+2)^2 * cost L b.t 1 / ((N:ℝ)+1) < ε at hN
  rw [dist_comm,Real.dist_eq]
  exact (b.cap_coeff zero_le_one (Cap.poly b.Lpos N) hm j).trans_lt (by
    rw [← mul_div_assoc]; exact hN)

def Param.lim (j : ℕ) : ℝ := (b.coeff_exists j).choose

theorem Param.coeff_tendsto (j : ℕ) :
    Tendsto (fun n => coeffs L b.t n j) atTop (𝓝 (b.lim j)) :=
  (b.coeff_exists j).choose_spec

theorem Param.approx (hR : 0 ≤ R) (hd : Cap L R d) (j : ℕ) :
    |coord b.t d j - b.lim j| ≤ ((j:ℝ)+2)^2 * (cost L b.t R / (n+1)) := by
  apply le_of_tendsto ((tendsto_const_nhds.sub (b.coeff_tendsto j)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact b.cap_coeff hR hd hm j

theorem Param.lim_bound (k : ℕ) :
    (∑ j ∈ range k, ((j:ℝ)+1) * |b.lim j|) ≤ budget b.t := by
  refine le_of_tendsto (tendsto_finsetSum (range k) (fun j _ =>
    (b.coeff_tendsto j).abs.const_mul ((j:ℝ)+1))) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  refine le_trans ?_ (b.coeff_bound (b.poly_rows m))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ_of_le hm))
    fun j _ _ => by positivity

theorem Param.lim_moment : Summable fun j : ℕ => ((j:ℝ)+1) * |b.lim j| :=
  summable_of_sum_range_le (fun i => by positivity) b.lim_bound

theorem Param.lim_abs : Summable fun j : ℕ => |b.lim j| :=
  b.lim_moment.of_nonneg_of_le (fun _ => abs_nonneg _) fun j =>
    le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg j))

def Param.a (j : ℕ) : ℝ := b.lim j / weight b.t (j+1)

theorem Param.a_abs (j : ℕ) : |b.a j| ≤ |b.lim j| := by
  rw [Param.a,abs_div,abs_of_pos (b.weight_pos _)]
  exact div_le_self (abs_nonneg _) (b.weight_one _)

theorem Param.a_moment : Summable fun j : ℕ => ((j:ℝ)+1) * |b.a j| :=
  b.lim_moment.of_nonneg_of_le (fun i => by positivity)
    fun j => mul_le_mul_of_nonneg_left (b.a_abs j) (by positivity)

theorem Param.a_sum : Summable fun j : ℕ => |b.a j| :=
  b.lim_abs.of_nonneg_of_le (fun _ => abs_nonneg _) b.a_abs

end TetrationEnergy.Single.RealFixed
