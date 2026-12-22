import TetrationEnergy.Single.Fixed.FixedPoint

/-! Explicit complex Taylor remainders for the continuation of the seam.
We work with the sums of exp(iz) and exp(−iz) to include complex arguments. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex

def cos9 (z : ℂ) := 1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320
def sin9 (z : ℂ) := z - z^3/6 + z^5/120 - z^7/5040

def cos16 (z : ℂ) :=
  1 - z^2/2 + z^4/24 - z^6/720 + z^8/40320 - z^10/3628800 +
    z^12/479001600 - z^14/87178291200

private def sin16 (z : ℂ) :=
  z - z^3/6 + z^5/120 - z^7/5040 + z^9/362880 - z^11/39916800 +
    z^13/6227020800 - z^15/1307674368000

set_option maxHeartbeats 500000 in
private theorem exp9 {z : ℂ} (hz : ‖z‖ ≤ 3.7) :
    ‖exp (z*I) - (cos9 z + sin9 z*I)‖ ≤ 2*‖z‖^9/362880 := by
  have he := Complex.exp_bound' (n := 9) (x := z*I) (by
    rw [norm_mul,norm_I,mul_one]; norm_num; linarith)
  have hh : (∑ k ∈ Finset.range 9, (z*I)^k / k.factorial) = cos9 z + sin9 z*I := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,mul_pow]
    norm_num [cos9,sin9,Nat.factorial,I_sq,I_pow_three,I_pow_four,
      I_pow_eq_pow_mod 5,
      I_pow_eq_pow_mod 6,
      I_pow_eq_pow_mod 7,
      I_pow_eq_pow_mod 8]
    ring
  rw [norm_mul,norm_I,mul_one,hh] at he
  refine he.trans_eq ?_
  norm_num [Nat.factorial]
  ring

set_option maxHeartbeats 1000000 in
private theorem exp16 {z : ℂ} (hz : ‖z‖ ≤ 3.7) :
    ‖exp (z*I) - (cos16 z + sin16 z*I)‖ ≤ 2*‖z‖^16/20922789888000 := by
  have he := Complex.exp_bound' (n := 16) (x := z*I) (by
    rw [norm_mul,norm_I,mul_one]; norm_num; linarith)
  have hh : (∑ k ∈ Finset.range 16, (z*I)^k / k.factorial) = cos16 z + sin16 z*I := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,mul_pow]
    norm_num [cos16,sin16,Nat.factorial,I_sq,I_pow_three,I_pow_four,
      I_pow_eq_pow_mod 5,
      I_pow_eq_pow_mod 6,
      I_pow_eq_pow_mod 7,
      I_pow_eq_pow_mod 8,
      I_pow_eq_pow_mod 9,
      I_pow_eq_pow_mod 10,
      I_pow_eq_pow_mod 11,
      I_pow_eq_pow_mod 12,
      I_pow_eq_pow_mod 13,
      I_pow_eq_pow_mod 14,
      I_pow_eq_pow_mod 15]
    ring
  rw [norm_mul,norm_I,mul_one,hh] at he
  refine he.trans_eq ?_
  norm_num [Nat.factorial]
  ring

private theorem split_error {z c s : ℂ} {ε : ℝ}
    (hp : ‖exp (z*I) - (c+s*I)‖ ≤ ε) (hm : ‖exp (-z*I) - (c+ -s*I)‖ ≤ ε) :
    ‖cos z - c‖ ≤ ε ∧ ‖sin z - s‖ ≤ ε := by
  have hs := (norm_add_le _ _).trans (add_le_add hp hm)
  have hd := (norm_sub_le _ _).trans (add_le_add hp hm)
  rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg] at hs hd
  rw [show cos z + sin z * I - (c+s*I) + (cos z + -sin z*I - (c+ -s*I)) =
    2*(cos z - c) by ring, norm_mul,Complex.norm_two] at hs
  rw [show cos z + sin z * I - (c+s*I) - (cos z + -sin z*I - (c+ -s*I)) =
    2*(sin z - s)*I by ring, norm_mul,norm_I,mul_one,norm_mul,Complex.norm_two] at hd
  exact ⟨by linarith only [hs], by linarith only [hd]⟩

theorem trig9 {z : ℂ} (hz : ‖z‖ ≤ 2.1) :
    ‖cos z - cos9 z‖ ≤ 2*‖z‖^9/362880 ∧ ‖sin z - sin9 z‖ ≤ 2*‖z‖^9/362880 := by
  refine split_error (exp9 (by linarith)) ?_
  have h := exp9 (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg,show cos9 (-z) = cos9 z by unfold cos9; ring,
    show sin9 (-z) = -sin9 z by unfold sin9; ring] at h
  exact h

theorem cosine_error {z : ℂ} (hz : ‖z‖ ≤ 3.7) :
    ‖cos z - cos16 z‖ ≤ 0.00012 := by
  have hm := exp16 (z := -z) (by rwa [norm_neg])
  rw [norm_neg,show cos16 (-z) = cos16 z by unfold cos16; ring,
    show sin16 (-z) = -sin16 z by unfold sin16; ring] at hm
  refine (split_error (exp16 hz) hm).1.trans ?_
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 16]

theorem sin_linear_error {z : ℂ} (hz : ‖z‖ ≤ 2.1) :
    ‖sin z - z‖ ≤ 0.21 * ‖z‖^3 := by
  have hh : ‖sin9 z - z‖ ≤ ‖z‖^3/6 + ‖z‖^5/120 + ‖z‖^7/5040 := by
    rw [show sin9 z-z = -z^3/6 + z^5/120 - z^7/5040 by unfold sin9;ring]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · simp
    · simp
  have ht := (norm_add_le _ _).trans (add_le_add (trig9 hz).2 hh)
  rw [sub_add_sub_cancel] at ht
  refine ht.trans ?_
  have h3 := pow_nonneg (norm_nonneg z) 3
  linarith only [h3, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) h3,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 4) h3,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 6) h3]

theorem sine_numerator {z : ℂ} (hz : ‖z‖ ≤ 1.42) :
    ‖z*cos z - sin z‖ ≤ 0.43*‖z‖^3 := by
  have hh : ‖z*cos9 z - sin9 z‖ ≤ ‖z‖^3/3 + ‖z‖^5/30 + ‖z‖^7/840 + ‖z‖^9/40320 := by
    rw [show z*cos9 z-sin9 z = -z^3/3 + z^5/30 - z^7/840 + z^9/40320 by
      unfold cos9 sin9;ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans ?_) ?_)) ?_) <;> simp
  have h := trig9 (z := z) (by linarith)
  have ht := (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hh (show ‖z*(cos z-cos9 z)‖ ≤
      ‖z‖*(2*‖z‖^9/362880) by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.1 (norm_nonneg _))))
    h.2)
  rw [show z*cos9 z - sin9 z + z*(cos z-cos9 z) - (sin z - sin9 z) = z*cos z - sin z by ring] at ht
  refine ht.trans ?_
  have h3 := pow_nonneg (norm_nonneg z) 3
  linarith only [h3, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) h3,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 4) h3,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 6) h3,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 7) h3]

end TetrationEnergy.Single.Fixed.Gluing
