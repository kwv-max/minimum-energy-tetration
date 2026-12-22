import TetrationEnergy.Single.RealFixed.Shape.Gap

/-! A finite bound on the fraction of an integer step and a Lipschitz estimate in height. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L)

theorem Param.piece_min_slope {x : ℝ} (hx : x ≤ 1) :
    p.t ≤ pieceSlope p.t * exp (log p.t*x) := by
  have hu : 1 ≤ pieceSlope p.t := by
    rw [pieceSlope]
    split
    · exact le_rfl
    · rename_i hn
      rw [le_div_iff₀ (sub_pos.mpr (p.small.lt_of_ne hn))]
      linarith only [Real.log_le_sub_one_of_pos p.pos]
  have hz : log p.t ≤ 0 := Real.log_nonpos p.pos.le p.small
  have hh := exp_le_exp.mpr (show log p.t ≤ log p.t * x by
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos hz (sub_nonpos.mpr hx)])
  rw [exp_log p.pos] at hh
  exact hh.trans (le_mul_of_one_le_left (exp_pos _).le hu)

theorem Param.piece_steep (hxy : y ≤ x) (hx : x ≤ 1) :
    p.t * (x-y) ≤ piece p.t x - piece p.t y := by
  rcases hxy.eq_or_lt with he|hl
  · rw [he,sub_self,sub_self,mul_zero]
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (piece p.t) hl
    (fun u _ => (p.piece_deriv u).continuousAt.continuousWithinAt)
    (fun u _ => (p.piece_deriv u).differentiableAt.differentiableWithinAt)
  rw [(p.piece_deriv z).deriv] at he
  exact (le_div_iff₀ (sub_pos.mpr hl)).mp
    ((p.piece_min_slope (hz.2.le.trans hx)).trans_eq he)

theorem Param.tower_lip (hy : 0 ≤ y) (hxy : y ≤ x) :
    p.tower x - p.tower y ≤ x-y := by
  rcases hxy.eq_or_lt with he|hl
  · rw [he,sub_self,sub_self]
  have hc := p.tower_concave.concaveOn
  have h₁ : y ∈ Ioi (-2:ℝ) := by exact (by linarith : -2 < y)
  have h₂ : x ∈ Ioi (-2:ℝ) := by exact (by linarith : -2 < x)
  have he := hc.slope_anti_adjacent (by norm_num : (-1:ℝ) ∈ Ioi (-2:ℝ)) h₂
    (by linarith : -1 < y) hl
  have hu : (p.tower y - p.tower (-1))/(y - -1) ≤ 1 := by
    rcases hy.eq_or_lt with hy'|ht
    · rw [← hy',show p.tower 0 = 1 from p.real_tower.1.zero,
        show p.tower (-1) = 0 from p.real_tower.1.neg_one]; norm_num
    have hd := hc.slope_anti_adjacent (by norm_num : (-1:ℝ) ∈ Ioi (-2:ℝ)) h₁
      (by norm_num : (-1:ℝ) < 0) ht
    rw [show p.tower 0 = 1 from p.real_tower.1.zero] at hd
    rw [show p.tower (-1) = 0 from p.real_tower.1.neg_one] at hd ⊢
    norm_num at hd
    rw [div_le_iff₀ (by linarith)]
    linarith only [(div_le_iff₀ ht).mp hd]
  exact (div_le_one (sub_pos.mpr hl)).mp (he.trans hu)

theorem Param.actual_fraction (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    piece p.t x ≤ fractionAt p.tower x n ∧
    (1-tipGap p (n+1)) * fractionAt p.tower x n ≤ piece p.t x := by
  have h₀ := Nat.cast_nonneg (α:=ℝ) n
  have hn : -2 < (n:ℝ) := by linarith
  have hh := p.full_chords (by linarith [hx.1] : -2 < n+x) (complement_mem hx)
  rw [show n+x+(1-x) = (n:ℝ)+1 by ring] at hh
  have he := p.upper_fraction (T:=p.tower) p.real_tower.1 hx n hh
  have ht : 0 < p.tower (n+1) := (p.tower_range (by linarith)).1
  obtain ⟨h₁,h₂⟩ := p.piece_mem (complement_mem hx)
  have hp := add_pos (sub_pos.mpr h₂) (mul_pos (mul_pos p.Lpos ht) h₁)
  have hu := (le_div_iff₀ hp).mp he
  have hl : piece p.t x ≤ fractionAt p.tower x n :=
    (le_div_iff₀ (cell_pos p.real_tower.1 n)).mpr (p.full_chords hn hx)
  refine ⟨hl,?_⟩
  apply le_of_mul_le_mul_left _ (add_pos (sub_pos.mpr h₂) (mul_pos p.pos h₁))
  rw [p.piece_balance]
  refine le_trans ?_ hu
  have hmul : p.t * (1-tipGap p (n+1)) = L*p.tower (n+1) := by
    have hv : p.t / exp p.t = L := (div_eq_iff (exp_pos _).ne').mpr p.fixed.symm
    rw [tipGap,Nat.cast_add_one,sub_div,div_self (exp_pos _).ne',sub_sub_cancel,
      ← mul_div_assoc,mul_comm p.t,mul_div_assoc,hv,mul_comm]
  have hb := mul_nonneg (p.gap_pos (n+1)).le (sub_nonneg.mpr h₂.le)
  rw [← hmul,mul_comm (fractionAt _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hb]) ((p.piece_mem hx).1.le.trans hl)

end TetrationEnergy.Single.RealFixed
