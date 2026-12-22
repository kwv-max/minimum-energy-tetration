import TetrationEnergy.Single.RealFixed.Uniform.Compact

/-! A single degree threshold absorbs every fixed power of n and s, uniformly for s ≥ 4. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Filter Topology
variable {s : ℝ} {n : ℕ}

theorem edge_profile_le (hs : 4 ≤ s) {d : ℕ} (hd : d ≤ n) :
    s^d * profile s n ≤ 4^d * profile 4 n := by
  have hp : 0 < s := by linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold profile
  rw [pow_add,pow_add,mul_div_assoc',mul_div_assoc',
    mul_div_mul_left _ _ (pow_pos hp _).ne',
    mul_div_mul_left _ _ (by positivity : (4:ℝ)^d ≠ 0)]
  gcongr

theorem uniform_absorb (j d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℝ}, 4 ≤ s →
      ((n:ℝ)+1)^j * (s^d * profile s n) ≤ (1/2:ℝ)^n := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (j+1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := ((tendsto_add_atTop_iff_nat 1).mpr ht).mul_const ((4:ℝ)^d*2)
  rw [zero_mul] at hu
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop d]
    with n hn hd s hs
  refine (mul_le_mul_of_nonneg_left (edge_profile_le hs hd)
    (by positivity : 0 ≤ ((n:ℝ)+1)^j)).trans ?_
  dsimp only [profile]
  rw [Nat.cast_add_one,pow_succ,pow_succ] at hn
  have hmul := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ (1/2:ℝ)^n)
  rw [one_mul] at hmul
  refine le_trans (le_of_eq ?_) hmul
  rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      div_pow, one_pow]
  ring

theorem half_exp_le_order :
    ∀ᶠ n : ℕ in atTop, (1/2:ℝ)^n ≤ 1/((n:ℝ)+1) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := ((tendsto_add_atTop_iff_nat 1).mpr ht).mul_const 2
  rw [zero_mul] at hu
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [Nat.cast_add_one,pow_one,pow_succ] at hn
  rw [le_div_iff₀ (by positivity)]
  linarith only [hn]

end TetrationEnergy.Single.RealFixed
