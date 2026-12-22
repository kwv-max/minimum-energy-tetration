import TetrationEnergy.Single.Above.Mark

/-! Global strict log-convexity of the derivative does not select a unique solution above the critical base. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {L a u : ℝ} {T : ℝ → ℝ}

/-- Positive velocity and strictly positive second derivative of its logarithm. -/
structure Qualifies (L : ℝ) (T : ℝ → ℝ) : Prop where
  solution : HeightSolution L T
  smooth : ContDiffOn ℝ 3 T (Ioi (-2))
  speed : ∀ h > -2, 0 < deriv T h
  curved : ∀ h > -2, 0 < second T h
  monotone : StrictMonoOn (first T) (Ioi (-2))
  convex : StrictConvexOn ℝ (Ioi (-2:ℝ)) (RealFixed.logSpeed T)

theorem example_exists (hl : 0 < L) (hb : -1 < log L) (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ T, Qualifies L T ∧ Mark T u := by
  obtain ⟨d,hd,he⟩ := balance_exists hb hu.1
  obtain ⟨W,b,g,hb',hw⟩ := (makeSeed hl hu hd he).realize hl hb
  obtain ⟨c,hc⟩ := marked (d:=d) hu hd g hb' hw
  refine ⟨trace W,⟨g.solution,g.smooth,fun _ hx => g.deriv_pos hx,?_,
    g.increases hl c,g.convex hl c⟩,hc⟩
  intro h hx
  unfold second first
  rw [(g.log_deriv_two hx).deriv]
  exact g.curvature hl c hx

/-- A continuum of distinct functions on the open domain, at every base above exp(1/e). -/
theorem many_strictly_convex (ha : exp (1 / exp 1) < a) :
    ∃ S : Icc (0:ℝ) 1 → ℝ → ℝ,
      (∀ u, Qualifies (log a) (S u) ∧ Mark (S u) u.val) ∧
      ∀ u v, EqOn (S u) (S v) (Ioi (-2)) → u = v := by
  have hl : 1 / exp 1 < log a :=
    (Real.log_exp _).symm.trans_lt (Real.log_lt_log (exp_pos _) ha)
  have hp := lt_trans (by positivity) hl
  have hb := Real.log_lt_log (by positivity) hl
  rw [Real.log_div one_ne_zero (exp_pos _).ne',Real.log_one,Real.log_exp,zero_sub] at hb
  choose S hS using (fun x : Icc (0:ℝ) 1 => example_exists hp hb x.property)
  exact ⟨S,hS,fun u v he => Subtype.ext (marks_unique he (hS v).1.monotone
    (hS u).2 (hS v).2)⟩

/-- Even if a candidate has already been selected by energy, there is a different
one satisfying the global real shape conditions. No premise on the candidate. -/
theorem other_solution (ha : exp (1 / exp 1) < a) (T : ℝ → ℝ) :
    ∃ U, Qualifies (log a) U ∧ ¬ EqOn U T (Ioi (-2)) := by
  obtain ⟨S,hs,hi⟩ := many_strictly_convex ha
  let x : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  let y : Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
  by_cases h : EqOn (S x) T (Ioi (-2))
  · refine ⟨S y,(hs y).1,fun he => ?_⟩
    exact zero_ne_one (congrArg Subtype.val (hi x y (h.trans he.symm)))
  · exact ⟨S x,(hs x).1,h⟩

end TetrationEnergy.Single.Above
