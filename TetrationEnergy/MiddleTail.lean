import TetrationEnergy.ShiftedDisk

/-! Finite estimates used in the single-order middle tail argument. -/
set_option autoImplicit false
namespace TetrationEnergy.MiddleTail

theorem binomial_term {n d : ℕ} (hd : d ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (n.choose d : ℝ) * t^d ≤ (1+t)^n := by
  rw [add_comm, add_pow]
  have h := Finset.single_le_sum
    (f := fun i => t ^ i * (1:ℝ)^(n-i) * (n.choose i : ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  rw [mul_comm (n.choose d : ℝ)]
  simpa only [one_pow, mul_one, Nat.succ_eq_add_one] using h

theorem correction_sum (d : ℕ) :
    (∑ i ∈ Finset.range (d+1),
      (3.01:ℝ)^i * (1/2:ℝ)^(d-i) * (d.choose i : ℝ)) = (3.51:ℝ)^d := by
  rw [← add_pow, show (3.01:ℝ)+1/2=3.51 by norm_num]

theorem band_power {k d h : ℕ} (hd : d ≤ k) (dh : d ≤ h)
    {t B : ℝ} (ht : 0 < t) (hb : t ≤ B) :
    (k.choose d : ℝ)*B^d ≤ (1+t)^k*(B/t)^h := by
  have h1 : 1 ≤ B/t := (le_div_iff₀ ht).mpr (by simpa using hb)
  calc
    _ = (k.choose d : ℝ)*t^d*(B/t)^d := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ ht.ne']
    _ ≤ _ := mul_le_mul (binomial_term hd ht.le)
      (pow_le_pow_right₀ h1 dh) (by positivity) (by positivity)

theorem absorb {A B M C : ℝ} (h : A ≤ B+M*C*A)
    (hm : M*C ≤ 1/2) (ha : 0 ≤ A) : A ≤ 2*B := by
  linarith [mul_le_mul_of_nonneg_right hm ha]

end TetrationEnergy.MiddleTail
