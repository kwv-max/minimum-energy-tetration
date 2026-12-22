import TetrationEnergy.Single.RealFixed.Geometric.Stopped

/-! The common weighted moment gives a geometric tail for every longer finite problem. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Filter Topology
variable {L s : ℝ} (p : Param L) {n m : ℕ}

def profile (s : ℝ) (n : ℕ) := ((n:ℝ)+1)/s^n

theorem profile_pos (hs : 0 < s) (n : ℕ) : 0 < profile s n := by
  unfold profile; positivity

theorem profile_zero (hs : 1 < s) : Tendsto (profile s) atTop (𝓝 0) := by
  have hp := zero_lt_one.trans hs
  have he := inv_lt_one_of_one_lt₀ hs
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 (inv_pos.mpr hp).le he
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hp).le he
  unfold profile
  simpa [div_eq_mul_inv,add_mul] using h₁.add h₂

theorem profile_tail (hs : 1 < s) :
    ∀ᶠ n in atTop, ∀ j ≥ n, profile s j ≤ profile s n := by
  have h1 := sub_pos.mpr hs
  have h0 := zero_lt_one.trans hs
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1/(s-1))))] with n hn j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    have he : 1 ≤ (j:ℝ)*(s-1) :=
      (div_le_iff₀ h1).mp (hn.trans (Nat.cast_le.mpr hj))
    unfold profile
    rw [Nat.cast_add_one,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (show (j:ℝ)+1+1 ≤ (j+1)*s by linarith only [he,hs])
        (pow_nonneg h0.le j)).trans_eq (by ring)

theorem Param.geometric_tail_at (hs : 1 < s) (he : p.F s = s)
    (hn : ∀ j ≥ n, profile s j ≤ profile s n) (m : ℕ) :
    (∑ j ∈ Ico n (m+1), |coeffs L p.t m j|) ≤
      (expoBudget p.t s/(s-1)) * profile s n := by
  have h₁ := sub_pos.mpr hs
  have h₀ := zero_lt_one.trans hs
  have h := p.exp_stopped_subset hs he (p.poly_rows m) (S:=Ico n (m+1))
    (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  rw [show (expoBudget p.t s/(s-1)) * profile s n = profile s n/(s-1) * expoBudget p.t s by ring]
  have hpos := profile_pos h₀ n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ profile s n/(s-1)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  calc
    (1:ℝ) = profile s i/(s-1) * ((s-1)*s^i/((i:ℝ)+1)) := by
      unfold profile
      field_simp
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (hn i (mem_Ico.mp hi).1) h₁.le)
      (p.expo_loss hs he _ _) (by positivity) (by have := profile_pos h₀ n; positivity)

theorem Param.geometric_tail (hs : 1 < s) (he : p.F s = s) :
    ∀ᶠ n in atTop, ∀ m,
    (∑ j ∈ Ico n (m+1), |coeffs L p.t m j|) ≤
      (expoBudget p.t s/(s-1)) * profile s n := by
  filter_upwards [profile_tail hs] with n hn
  exact p.geometric_tail_at hs he hn

end TetrationEnergy.Single.RealFixed
