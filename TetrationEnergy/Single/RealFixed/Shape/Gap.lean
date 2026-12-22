import TetrationEnergy.Single.RealFixed.Shape.Conclusion

/-! A base-independent clock for the distance of an integer iterate from the first fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L)

def tipGap (p : Param L) (n : ℕ) := (exp p.t - p.tower n)/exp p.t

theorem Param.node_bounds (n : ℕ) : 1 ≤ p.tower n ∧ p.tower n < exp p.t := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  exact ⟨p.real_tower.1.zero.symm.le.trans (p.real_tower.1.strict.monotoneOn
    (by norm_num) (show -2 < (n:ℝ) by linarith) hn),
    p.below p.real_tower.1 (by linarith : -2 < (n:ℝ))⟩

theorem Param.gap_pos (n : ℕ) : 0 < tipGap p n :=
  div_pos (sub_pos.mpr (p.node_bounds n).2) (exp_pos _)

theorem Param.gap_step (n : ℕ) :
    tipGap p (n+1) = 1-exp (-(p.t*tipGap p n)) := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have he : -(p.t*tipGap p n) = L * p.tower n - p.t := by
    unfold tipGap
    have hh : p.t / exp p.t = L := (div_eq_iff (exp_pos _).ne').mpr p.fixed.symm
    rw [mul_div_left_comm,hh]
    linarith only [p.fixed]
  rw [he,exp_sub,tipGap,Nat.cast_add_one,
    show p.tower (n+1) = exp (L*p.tower n) from p.real_tower.1.step _ (by linarith)]
  field_simp

theorem Param.gap_contract (n : ℕ) : tipGap p (n+1) ≤ p.t * tipGap p n := by
  rw [p.gap_step]
  linarith only [add_one_le_exp (-(p.t*tipGap p n))]

theorem Param.gap_geo (n : ℕ) :
    tipGap p n ≤ p.t^n * (1 - 1/exp p.t) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,tipGap,Nat.cast_zero,show p.tower 0 = 1 from p.real_tower.1.zero,
      sub_div,div_self (exp_pos _).ne']
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (p.gap_contract n).trans (mul_le_mul_of_nonneg_left ih p.pos.le)

theorem rational_upper (hx : 0 ≤ x) : 1 - exp (-x) ≤ 2*x/(2+x) := by
  let g : ℝ → ℝ := fun y => (y+2)-(2-y)*exp y
  have hg (y : ℝ) : HasDerivAt g (1+(y-1)*exp y) y := by
    have hh := ((hasDerivAt_id' y).add_const 2).sub
      (((hasDerivAt_id' y).const_sub 2).mul (hasDerivAt_exp y))
    convert hh using 1 <;> first | rfl | ring
  have hm : Monotone g := by
    apply monotone_of_deriv_nonneg (fun y => (hg y).differentiableAt)
    intro y
    rw [(hg y).deriv]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    linarith
  have h : 0 ≤ (x+2)-(2-x)*exp x := by simpa [g] using hm hx
  rw [le_div_iff₀ (by positivity),exp_neg]
  field_simp
  linarith only [h]

theorem Param.gap_order (n : ℕ) : tipGap p n ≤ 2 / ((n:ℝ)+2) := by
  induction n with
  | zero =>
    refine (p.gap_geo 0).trans ?_
    rw [pow_zero,one_mul,Nat.cast_zero,zero_add,div_self (by norm_num : (2:ℝ) ≠ 0)]
    exact sub_le_self _ (by positivity)
  | succ n ih =>
    have hh := mul_pos p.pos (p.gap_pos n)
    have hu := (mul_le_of_le_one_left (p.gap_pos n).le p.small).trans ih
    rw [p.gap_step,Nat.cast_add_one]
    refine (rational_upper hh.le).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < (n:ℝ)+2)).mp hu]

end TetrationEnergy.Single.RealFixed
