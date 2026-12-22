import TetrationEnergy.Single.RealFixed.Shape.Convex

/-! A real-variable characterization of the energy limit. One-sided chords suffice. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L) {T : ℝ → ℝ}

/-- The canonical tower satisfies the lower bound on every unit interval. -/
theorem Param.full_chords (hx : -2 < x) (hy : y ∈ Ioo (0:ℝ) 1) :
    piece p.t y * (p.tower (x+1) - p.tower x) ≤ p.tower (x+y) - p.tower x := by
  refine p.chord_of_ratio (fun t ht => p.tower_diff (by linarith only [hx,ht.1])) ?_ hy
  intro u v hu hv h₁
  have hd : ∀ t > -2, DifferentiableAt ℝ p.tower t ∧ 0 < deriv p.tower t :=
    fun _ hh => ⟨p.tower_diff hh,p.tower_deriv_pos hh⟩
  exact p.deriv_ratio (p.tower_deriv_pos (by linarith)) (p.tower_deriv_pos (by linarith))
    (p.logSpeed_bound p.real_tower.1 (by linarith) hd p.log_convex.convexOn
      (by linarith) (by linarith) (by linarith))

theorem Param.log_convex_unique (ht : HeightSolution L T) (hc : TailConvex T) :
    EqOn T p.tower (Ioi (-2)) :=
  p.lower_chords_unique ht p.real_tower.1 (p.lower_of_convex ht hc) p.lower_chords

/-- The energy minimizers converge to the unique tower characterized by
eventual convexity of the logarithm of the height derivative. -/
theorem convex_selection {a : ℝ} (ha : a ∈ Ioc (1:ℝ) (exp (1 / exp 1))) :
    let p := byBase a ha
    HeightSolution (log a) p.tower ∧
    (∀ x > -2, 0 < deriv p.tower x) ∧
    StrictConcaveOn ℝ (Ioi (-2)) p.tower ∧
    StrictConvexOn ℝ (Ioi (-2)) (logSpeed p.tower) ∧
    (∀ T, HeightSolution (log a) T → TailConvex T ∨ LowerChords p.t T →
        EqOn T p.tower (Ioi (-2))) ∧
    TendstoUniformlyOn (fun k => recoveredTower (log a) (minimumAt (log a) k))
      p.tower atTop (Ioi (-2)) := by
  let p := byBase a ha
  refine ⟨p.real_tower.1,fun _ hx => p.tower_deriv_pos hx,p.tower_concave,p.log_convex,
    fun T ht hc => ?_,p.tower_uniform⟩
  rcases hc with h|h
  · exact p.log_convex_unique ht h
  · exact p.lower_chords_unique ht p.real_tower.1 h p.lower_chords

/-- At a = exp(1/e) ordinary concavity on any tail suffices. -/
theorem critical_chords (hc : ∃ c : ℝ, ConcaveOn ℝ (Ioi c) T) : LowerChords 1 T := by
  obtain ⟨c,h⟩ := hc
  filter_upwards [eventually_gt_atTop c] with t ht y hy
  have he := h.2 (show t ∈ Ioi c from ht) (show t+1 ∈ Ioi c by
    exact (by linarith : c < t+1)) (sub_nonneg.mpr hy.2.le) hy.1.le (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1-y)*t+y*(t+1) = t+y by ring] at he
  simp only [piece,if_true]
  linarith only [he]

theorem critical_concavity :
    ∃ W, HeightSolution (1/exp 1) W ∧ StrictConcaveOn ℝ (Ioi (-2)) W ∧
      (∀ T, HeightSolution (1/exp 1) T → (∃ c : ℝ, ConcaveOn ℝ (Ioi c) T) →
        EqOn T W (Ioi (-2))) ∧
      TendstoUniformlyOn (fun k => recoveredTower (1/exp 1) (minimumAt (1/exp 1) k))
        W atTop (Ioi (-2)) := by
  let p : Param (1/exp 1) := ⟨1,zero_lt_one,le_rfl,div_mul_cancel₀ _ (exp_pos 1).ne'⟩
  exact ⟨p.tower,p.real_tower.1,p.tower_concave,fun T ht hc =>
    p.lower_chords_unique ht p.real_tower.1 (critical_chords hc) p.lower_chords,
    p.tower_uniform⟩

end TetrationEnergy.Single.RealFixed
