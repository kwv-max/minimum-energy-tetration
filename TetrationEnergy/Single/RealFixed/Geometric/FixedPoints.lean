import TetrationEnergy.Single.RealFixed.Conclusion

/-! The two real fixed points are determined by the base alone. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set
variable {L q : ℝ}

theorem second_exists (hL : 0 < L) (hu : L < 1 / exp 1) :
    ∃ q, exp 1 < q ∧ exp (L*q) = q := by
  let y := exp 1 + 4/L^2
  have hy : exp 1 < y := lt_add_of_pos_right _ (by positivity)
  have hp : 0 < y := (exp_pos _).trans hy
  have h₀ : exp (L*exp 1) - exp 1 < 0 :=
    sub_neg.mpr (exp_lt_exp.mpr ((lt_div_iff₀ (exp_pos _)).mp hu))
  have h₁ : 0 ≤ exp (L*y) - y := by
    have hl : 4 ≤ y * L^2 := (div_le_iff₀ (by positivity)).mp
      (le_add_of_nonneg_left (exp_pos 1).le)
    have hs : L*y/2 ≤ exp (L*y/2) := (le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)
    have hh : y ≤ (L*y/2)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl hp.le]
    rw [sub_nonneg,show exp (L*y) = exp (L*y/2)^2 by
      rw [sq,← exp_add,add_halves]]
    exact hh.trans (pow_le_pow_left₀ (by positivity) hs 2)
  have hc : Continuous (fun x : ℝ => exp (L*x) - x) := by fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hy.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (exp (L*exp 1) - exp 1) (exp (L*y) - y) from ⟨h₀.le,h₁⟩)
  have hh : exp (L*q) - q = 0 := he
  refine ⟨q,hq.1.lt_of_ne ?_,sub_eq_zero.mp hh⟩
  rintro rfl
  exact h₀.ne hh

theorem second_maximal (hq : exp 1 < q) (he : exp (L*q) = q) :
    IsGreatest {x : ℝ | exp (L*x) = x} q := by
  have hh := exp_lt_exp.mp (hq.trans_eq he.symm)
  have hp := (exp_pos _).trans hq
  refine ⟨he,fun y hy => le_of_not_gt fun h => ?_⟩
  have h₁ : q * exp (L*(y-q)) = y := by
    conv_lhs => lhs; rw [← he]
    rw [← exp_add,show L*q+L*(y-q) = L*y by ring]
    exact hy
  have h₂ := (mul_le_mul_of_nonneg_left (add_one_le_exp (L*(y-q))) hp.le).trans_eq h₁
  nlinarith only [h₂,mul_pos (sub_pos.mpr hh) (sub_pos.mpr h)]

theorem fixed_points (p : Param L) (hq : exp 1 < q) (he : exp (L*q) = q) (x : ℝ) :
    exp (L*x) = x ↔ x = exp p.t ∨ x = q := by
  refine ⟨fun h => ?_,?_⟩
  · rcases le_or_gt (L*x) 1 with hl|hl
    · let r : Param L := ⟨L*x,mul_pos p.Lpos ((exp_pos _).trans_eq h),hl,by rw [h]⟩
      have hd := r.result.first.unique p.result.first
      exact Or.inl (h.symm.trans hd)
    · exact Or.inr ((second_maximal ((exp_lt_exp.mpr hl).trans_eq h) h).unique
        (second_maximal hq he))
  rintro (rfl|rfl)
  · exact p.p_fixed
  · exact he

theorem Param.strict (p : Param L) (hu : L < 1 / exp 1) : p.t < 1 := by
  have h := p.fixed
  refine p.small.lt_of_ne fun he => ?_
  rw [he] at h
  exact ((lt_div_iff₀ (exp_pos _)).mp hu).ne h

theorem Param.ratio (p : Param L) (he : exp (L*q) = q) :
    p.F (q/exp p.t) = q/exp p.t := by
  have h := p.rescale (q/exp p.t)
  rw [mul_div_cancel₀ _ (exp_pos _).ne',he] at h
  exact (eq_div_iff (exp_pos _).ne').mpr ((mul_comm _ _).trans h)

end TetrationEnergy.Single.RealFixed
