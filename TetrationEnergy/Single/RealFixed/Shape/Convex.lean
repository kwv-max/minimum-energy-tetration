import TetrationEnergy.Single.RealFixed.Shape.Asymptotic
import TetrationEnergy.Single.RealFixed.Shape.Lower

/-! From the common limiting slope to strict convexity on the whole height axis. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L : ℝ} (p : Param L)

theorem Param.slope_increases :
    StrictMonoOn (deriv (logSpeed p.tower)) (Ioi (-2:ℝ)) := by
  intro x hx y hy hxy
  change -2 < x at hx
  change -2 < y at hy
  let d := fun n : ℕ => deriv (logSpeed p.tower) (n+y) - deriv (logSpeed p.tower) (n+x)
  have hd : StrictAnti d := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hn := Nat.cast_nonneg (α:=ℝ) n
    have ha : -2 < (n:ℝ)+x := by linarith
    have hb : -2 < (n:ℝ)+y := by linarith
    have h := p.deriv_anti ha hb (add_lt_add_right hxy n)
    unfold d
    rw [Nat.cast_add_one,add_right_comm,add_right_comm (n:ℝ) 1 x,
      p.log_rule_deriv ha,p.log_rule_deriv hb]
    linarith only [mul_lt_mul_of_pos_left h p.Lpos]
  have ht : Tendsto d atTop (𝓝 0) := by
    have h := (p.log_rule_limit.comp (tendsto_atTop_add_const_right atTop y
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).sub (p.log_rule_limit.comp
      (tendsto_atTop_add_const_right atTop x (tendsto_natCast_atTop_atTop (R:=ℝ))))
    rw [sub_self] at h
    exact h
  have hpos := (hd.antitone.le_of_tendsto ht 1).trans_lt (hd (by norm_num : (0:ℕ) < 1))
  simpa [d] using hpos

theorem Param.tower_concave : StrictConcaveOn ℝ (Ioi (-2:ℝ)) p.tower :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi _) p.real_tower.1.cont
    (p.deriv_anti.mono interior_subset)

theorem Param.log_convex : StrictConvexOn ℝ (Ioi (-2:ℝ)) (logSpeed p.tower) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun _ hx => (p.logSpeed_diff hx).continuousAt.continuousWithinAt)
    (p.slope_increases.mono interior_subset)

theorem Param.tail_convex : TailConvex p.tower :=
  ⟨-2,fun _ hx => ⟨p.tower_diff hx,p.tower_deriv_pos hx⟩,p.log_convex.convexOn⟩

theorem Param.lower_chords : LowerChords p.t p.tower :=
  p.lower_of_convex p.real_tower.1 p.tail_convex

end TetrationEnergy.Single.RealFixed
