import TetrationEnergy.Witness
import TetrationEnergy.TaylorBudget

/-! 모형의 추상 함수를 쓰지 않고 가중 도함수 벡터에서 직접 얻는 다항식 상한. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open RealScale Set Filter Topology MeasureTheory

variable {k : ℕ}

def normal (u : Space k) (i : ℕ) := ‖entry k i u‖ / ((i+1).factorial : ℝ)
def major (u : Space k) (Y : ℝ) (i : ℕ) := ((i:ℝ)+1) * (normal u i * Y^(i+1))

theorem sum_major {Y : ℝ} (hy : 0 < Y) (u : Space k) (hk : 3 ≤ k)
    (he : energy Y⁻¹ u ≤ (Real.log k)^2) :
    ∑ i ∈ Finset.range k, major u Y i ≤ 2 * Real.log k := by
  rw [energy_formula _ (inv_pos.mpr hy)] at he
  unfold scaledSum at he
  simp only [inv_inv] at he
  have hp := Real.log_pos (by exact_mod_cast (show 1 < k by omega) : (1:ℝ) < k)
  have ht : ∑ i ∈ Finset.range k, ((i:ℝ)+1)^2 * (major u Y i)^2 ≤ 2*(1+(0:ℝ)^2)*(Real.log k)^2 := by
    apply le_trans _ (he.trans (by nlinarith [sq_nonneg (Real.log k)]))
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_succ]
    unfold major normal
    exact le_of_eq (by ring)
  simpa using sum_bound _ _ _ _ hp ht

theorem positive_terms {Y : ℝ} (hy : 0 < Y) (u : Space k) (m : ℝ) (i : ℕ) :
    ‖taylor u m (i+1)‖ * Y^(i+1) ≤ major u Y i + Y⁻¹ * major u Y (i+1) := by
  rw [taylor,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i+1).factorial)]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (trace_bound u i m) (Nat.cast_nonneg _)) (pow_pos hy _).le).trans
  rw [add_div,add_mul]
  apply add_le_add
  · exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i] :
      1 ≤ (i:ℝ)+1)
  · unfold major normal
    rw [Nat.factorial_succ (i+1), Nat.cast_mul, Nat.cast_succ (i+1), pow_succ Y (i+1)]
    exact le_of_eq (by field_simp)

def rawBudget (Y : ℝ) : ℝ := 4+6*Y⁻¹

theorem polynomial_bound {Y : ℝ} (hy : 0 < Y) (u : Space k) (hk : 3 ≤ k)
    (he : energy Y⁻¹ u ≤ (Real.log k)^2) (m : ℝ) :
    ∑ j ∈ Finset.range k, ‖taylor u m j‖ * Y^j ≤ rawBudget Y * Real.log k := by
  have hs := sum_major hy u hk he
  have hn (i : ℕ) : 0 ≤ major u Y i := by unfold major normal; positivity
  have h0 := (Finset.single_le_sum (f := major u Y) (s := Finset.range k)
    (fun i _ => hn i) (Finset.mem_range.mpr (by omega : 0 < k))).trans hs
  simp only [major,normal,Nat.cast_zero,zero_add,one_mul,Nat.factorial_one,Nat.cast_one,
    div_one,pow_one] at h0
  have hh : ‖entry k 0 u‖ ≤ Y⁻¹*(2*Real.log k) := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hy).mpr h0
  have h1 : 1 ≤ 2*Real.log k := by
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have h3 := inv_anti₀ (by norm_num : (0:ℝ) < 2) h2
    linarith [Real.one_sub_inv_le_log_of_pos (by linarith : 0 < (k:ℝ))]
  have hr : Finset.range k = Finset.range ((k-1)+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have htail : ∑ i ∈ Finset.range (k-1), major u Y (i+1) ≤ 2 * Real.log k := by
    rw [hr, Finset.sum_range_succ'] at hs
    exact (le_add_of_nonneg_right (hn 0)).trans hs
  have hhead := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le k 1)) (fun i _ _ => hn i)).trans hs
  have hp := Finset.sum_le_sum (s := Finset.range (k-1)) (fun i _ => positive_terms hy u m i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  have hpol := hp.trans (add_le_add hhead (mul_le_mul_of_nonneg_left htail (inv_pos.mpr hy).le))
  rw [hr,Finset.sum_range_succ',taylor,Complex.norm_real,Real.norm_eq_abs,pow_zero,mul_one]
  unfold rawBudget
  linarith [primitive_bound u m]

end TetrationEnergy.Jets
