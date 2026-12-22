import TetrationEnergy.Single.RealFixed.Geometric.Velocity

/-! Uniform Cauchy constants when K controls the reciprocal multiplier. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


variable {L K r : ℝ} (p : Param L)

theorem total_majorant (h0 : 0 ≤ r) (hr : r < 1) :
    total r ≤ 4 * (1-r)⁻¹ ^ 3 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one' 2 (r:=r)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])).mul_left 4
  rw [Ring.inverse_eq_inv] at h
  have hs := geom_sum (by rwa [abs_of_nonneg h0] : |r| < 1)
  refine hasSum_le (fun j => ?_) hs h
  rw [geom, Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat, pow_succ r j, ← mul_assoc 4,
    mul_comm (r^j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (sq_nonneg _) hr.le).trans
      (by nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)])) (pow_nonneg h0 _)

theorem Param.small_exp : exp p.t ≤ 3 :=
  (exp_le_exp.mpr p.small).trans (by linarith only [exp_one_lt_d9])

theorem Param.inv_scale (ht : 1 ≤ K*p.t) : 0 < K ∧ 1 ≤ K ∧ 1/p.t ≤ K ∧ 1/L ≤ 3*K := by
  have hi := (div_le_iff₀ p.pos).mpr ht
  have hK := (div_pos zero_lt_one p.pos).trans_le hi
  have he : 1 ≤ K := ht.trans (mul_le_of_le_one_right hK.le p.small)
  refine ⟨hK,he,hi,(div_le_iff₀ p.Lpos).mpr (ht.trans ?_)⟩
  rw [← p.fixed,mul_right_comm 3 K L,mul_comm _ K]
  exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right p.small_exp p.Lpos.le) hK.le

theorem Param.inv_width (ht : 1 ≤ K*p.t) : (width p.t)⁻¹ ≤ 2*K := by
  have hK := (p.inv_scale ht).1
  rw [inv_le_iff_one_le_mul₀ p.width_pos, width]
  nlinarith only [ht,mul_le_mul_of_nonneg_left (add_one_le_exp p.t) hK.le]

theorem Param.fraction_pos : 0 < fraction p.t :=
  div_pos (add_pos zero_lt_one p.width_pos) (exp_pos _)

theorem Param.inv_gap (ht : 1 ≤ K*p.t) : (1-fraction p.t)⁻¹ ≤ 6*K := by
  have hK := (p.inv_scale ht).1
  have he : 1 - fraction p.t = width p.t / exp p.t := by
    rw [fraction,width]; field_simp; ring
  rw [he,inv_div,div_eq_mul_inv]
  exact (mul_le_mul p.small_exp (p.inv_width ht) (by have := p.width_pos; positivity)
    (by norm_num)).trans_eq (by ring)

def jetScale (j : ℕ) : ℝ := j.factorial * (4*6^3) * 2^j

theorem Param.factor_control (ht : 1 ≤ K*p.t) (j : ℕ) :
    factorJet p.t j ≤ jetScale j * K^(j+3) := by
  have hK := (p.inv_scale ht).1
  have hw := p.width_pos
  have hr := sub_pos.mpr p.fraction_lt
  rw [factorJet,div_eq_mul_inv,← inv_pow]
  calc
    _ ≤ j.factorial * (4*(6*K)^3) * (2*K)^j := by
      have hu := (total_majorant p.fraction_pos.le p.fraction_lt).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (p.inv_gap ht) 3)
          (by norm_num : (0:ℝ) ≤ 4))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        (pow_le_pow_left₀ (by positivity) (p.inv_width ht) j) (by positivity) (by positivity)
    _ = _ := by rw [jetScale,pow_add,mul_pow]; ring

end TetrationEnergy.Single.RealFixed
