import TetrationEnergy.Single.RealFixed.Interpolation.Weight

/-! Error of the corrected interpolation in terms of computed integer values. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x : ℝ} (p : Param L)

@[simp] theorem node_zero (L : ℝ) : node L 0 = 1 := rfl

@[simp] theorem node_one (L : ℝ) : node L 1 = exp L := by
  rw [node_succ L 0,node_zero,step,mul_one]

theorem Param.corrected_end (hx : x = 0 ∨ x = 1) (n : ℕ) :
    corrected L p.t n x = p.tower x := by
  rw [corrected,p.sample,p.sample,Nat.cast_add_one]
  rcases hx with h|h
  · subst x
    rw [piece_zero,correctedWeight_zero,zero_mul,add_zero]
    simpa using undo p.Lpos p.real_tower.1 (by norm_num : (-2:ℝ) < 0) n
  · subst x
    rw [p.piece_one,correctedWeight_one,one_mul,add_sub_cancel]
    exact undo p.Lpos p.real_tower.1 (by norm_num : (-2:ℝ) < 1) n

theorem Param.corrected_error (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |p.tower x - corrected L p.t n x| ≤
      (exp L - 1) * spanAt L n * remaining L p.t n / 96 := by
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr p.Lpos)
  by_cases he : x = 0 ∨ x = 1
  · rw [p.corrected_end he,sub_self,abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hd.le (p.span_pos n).le) (p.rem_pos n).le)
      (by norm_num)
  push Not at he
  have hu := mem_Ioo.mpr ⟨hx.1.lt_of_ne he.1.symm,hx.2.lt_of_ne he.2⟩
  obtain ⟨y,hy,hq,hh⟩ := p.corrected_match hu n
  have hh' := p.odds_dist hu hy n
  rw [node_zero,node_one,hh] at hh'
  rw [hq]
  linarith only [hh'.trans (mul_le_mul_of_nonneg_left (p.odds_shift hu n) hd.le)]

theorem Param.geometric_interpolation (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |p.tower x - corrected L p.t n x| ≤
      (exp L - 1) * (p.t^(n+1) * (1 - 1/exp p.t))^2 / 96 := by
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr p.Lpos)
  have hh : remaining L p.t n ≤ p.t^(n+1) * (1 - 1/exp p.t) := by
    rw [p.gap_scale,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.gap_geo n) p.pos.le
  have hs : spanAt L n ≤ remaining L p.t n := by
    rw [remaining_step L p.t n]
    exact le_add_of_nonneg_right (p.rem_pos _).le
  refine (p.corrected_error hx n).trans ?_
  rw [sq,mul_assoc (exp L-1)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (hs.trans hh) hh (p.rem_pos n).le ((p.rem_pos n).le.trans hh)) hd.le)
    (by norm_num)

end TetrationEnergy.Single.RealFixed
