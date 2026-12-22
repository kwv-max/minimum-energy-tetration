import TetrationEnergy.Single.RealFixed.Uniform.Budget
import TetrationEnergy.Single.RealFixed.Geometric.FixedPoints

/-! The second fixed point controls all small-multiplier denominators. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


variable {L s R : ℝ} (p : Param L)

theorem Param.small_pair (ht : p.t ≤ 1/4) :
    ∃ s, 4 ≤ s ∧ 1 ≤ s*p.t ∧ p.F s = s := by
  have hl : L < 1 / exp 1 := by
    have h := (le_mul_of_one_le_right p.Lpos.le p.p_gt.le).trans_eq p.fixed
    have he := exp_one_lt_d9
    rw [lt_div_iff₀ (exp_pos 1)]
    nlinarith only [h,ht,he,mul_pos p.Lpos (sub_pos.mpr he)]
  obtain ⟨q,hq,he⟩ := second_exists p.Lpos hl
  have hq' := exp_lt_exp.mp (hq.trans_eq he.symm)
  have h : 1 ≤ (q/exp p.t)*p.t := by
    refine hq'.le.trans_eq ?_
    calc
      L * q = (q / exp p.t) * (L * exp p.t) := by field_simp
      _ = _ := by rw [p.fixed]
  have hp := div_pos ((exp_pos 1).trans hq) (exp_pos p.t)
  exact ⟨_,by nlinarith only [h,mul_le_mul_of_nonneg_left ht hp.le],h,p.ratio he⟩

theorem Param.small_top (ht : p.t ≤ 1/4) (hs : 4 ≤ s) (hk : 1 ≤ s*p.t)
    (he : p.F s = s) : expCost p.t s ≤ 18*s^3 := by
  have hh : 1 ≤ (s-1)*(1-p.t)/2 := by
    nlinarith only [mul_le_mul
      (by linarith : 3 ≤ s-1) (by linarith : 3/4 ≤ 1-p.t)
      (by norm_num : (0:ℝ) ≤ 3/4) (by linarith : 0 ≤ s-1)]
  exact (div_le_self (expoBudget_nn _ (by linarith)) hh).trans (p.expo_bounded hk he)

def edgeCost (R : ℝ) : ℝ := (3*R + R)*18+18

theorem Param.small_error (ht : p.t ≤ 1/4) (hs : 4 ≤ s) (hk : 1 ≤ s*p.t)
    (he : p.F s = s) (hR : 0 ≤ R) : expError L p.t s R ≤ edgeCost R * s^4 := by
  obtain ⟨h₀,h₁,-,hi⟩ := p.inv_scale hk
  have hr : R/L ≤ 3*R*s := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hi hR).trans_eq (by ring)
  have hg : R ≤ R*s := le_mul_of_one_le_right hR h₁
  have ha := add_le_add hr hg
  have hb := p.small_top ht hs hk he
  have hu := (div_le_self (expoBudget_nn p.t h₀.le)
    (show 1 ≤ s-1 by linarith)).trans (p.expo_bounded hk he)
  have hw : 18*s^3 ≤ 18*s^4 := by gcongr; norm_num
  exact (add_le_add (mul_le_mul ha hb (p.expCost_nn (by linarith)) (by positivity))
    (hu.trans hw)).trans_eq (by unfold edgeCost; ring)

theorem edge_mono (hs : 4 ≤ s) (n : ℕ) : ∀ i ≥ n, profile s i ≤ profile s n := by
  intro i hi
  have h0 : 0 < s := by linarith
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    refine le_trans ?_ ih
    unfold profile
    rw [Nat.cast_add_one,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (i:ℝ)+1+1 ≤ (i+1)*s := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) i,hs,
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) i)]
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg h0.le i)).trans_eq (by ring)

end TetrationEnergy.Single.RealFixed
