import TetrationEnergy.Single.Above.Conclusion
import TetrationEnergy.Single.RealFixed.Shape.Conclusion

/-! Sharp threshold for selection by log-convexity of the height derivative. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {a L : ℝ} {T : ℝ → ℝ}

/-- Uniqueness is on the natural height interval. Values outside it are immaterial. -/
def Determines (P : (ℝ → ℝ) → Prop) :=
  ∃ T, P T ∧ ∀ U, P U → EqOn U T (Ioi (-2))

def GlobalShape (L : ℝ) (T : ℝ → ℝ) :=
  HeightSolution L T ∧ (∀ x > -2, DifferentiableAt ℝ T x ∧ 0 < deriv T x) ∧
    StrictConvexOn ℝ (Ioi (-2:ℝ)) (RealFixed.logSpeed T)

theorem Qualifies.globalShape (q : Qualifies L T) : GlobalShape L T := by
  refine ⟨q.solution,fun x hx => ⟨?_,q.speed _ hx⟩,q.convex⟩
  exact q.smooth.differentiableOn (by norm_num) x hx |>.differentiableAt (lt_mem_nhds hx)

theorem GlobalShape.tail (p : GlobalShape L T) : RealFixed.TailConvex T :=
  ⟨-2,p.2.1,p.2.2.convexOn⟩

/-- The threshold is exact, both with the strong condition on every height
and with weak convexity required only after some real height. -/
theorem shape_iff (ha : 1 < a) :
    (Determines (GlobalShape (log a)) ↔ a ≤ exp (1/exp 1)) ∧
    (Determines (fun T => HeightSolution (log a) T ∧ RealFixed.TailConvex T) ↔
      a ≤ exp (1/exp 1)) := by
  rcases le_or_gt a (exp (1/exp 1)) with h|h
  · let p := RealFixed.byBase a ⟨ha,h⟩
    have hp : GlobalShape (log a) p.tower :=
      ⟨p.real_tower.1,fun _ hx => ⟨p.tower_diff hx,p.tower_deriv_pos hx⟩,p.log_convex⟩
    exact ⟨iff_of_true ⟨p.tower,hp,fun _ hq => p.log_convex_unique hq.1 hq.tail⟩ h,
      iff_of_true ⟨p.tower,⟨hp.1,hp.tail⟩,fun _ hq => p.log_convex_unique hq.1 hq.2⟩ h⟩
  · constructor
    · refine iff_of_false ?_ h.not_ge
      rintro ⟨T,_,hu⟩
      obtain ⟨U,hU,hne⟩ := other_solution h T
      exact hne (hu U hU.globalShape)
    · refine iff_of_false ?_ h.not_ge
      rintro ⟨T,_,hu⟩
      obtain ⟨U,hU,hne⟩ := other_solution h T
      exact hne (hu U ⟨hU.solution,hU.globalShape.tail⟩)

end TetrationEnergy.Single.Above
