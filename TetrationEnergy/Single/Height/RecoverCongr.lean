import TetrationEnergy.Single.Height.HeightsBase

/-! The recovered coordinates depend only on the values on the closed
unit interval. The equality of the chosen inverses holds on the line. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding
variable {f g : ℝ → ℝ}

theorem time_congr (h : EqOn f g (Icc 0 1)) : EqOn (time f) (time g) (Icc 0 1) := by
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact fun _ ht => congrArg Inv.inv (h (Icc_subset_Icc_right hx.2 ht))

theorem recoveredAbel_congr (h : EqOn f g (Icc 0 1)) :
    EqOn (recoveredAbel f) (recoveredAbel g) (Icc 0 1) := by
  intro x hx
  rw [recoveredAbel,recoveredAbel,time_congr h hx,time_congr h (right_mem_Icc.mpr zero_le_one)]

theorem recoveredInverse_eq (h : EqOn f g (Icc 0 1)) :
    recoveredInverse f = recoveredInverse g := by
  classical
  let pick (p : ℝ → Prop) : ℝ :=
    if hp : ∃ x, p x then Classical.choose hp else Classical.choice (inferInstance : Nonempty ℝ)
  funext y
  have he : (fun x => x ∈ Icc (0:ℝ) 1 ∧ recoveredAbel f x = y) =
      fun x => x ∈ Icc (0:ℝ) 1 ∧ recoveredAbel g x = y := by
    funext x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [recoveredAbel_congr h hx]
    simp [hx]
  exact congrArg pick he

theorem recoveredInverse_congr (h : EqOn f g (Icc 0 1)) :
    EqOn (recoveredInverse f) (recoveredInverse g) (Icc (-1) 0) := by
  rw [recoveredInverse_eq h]
  exact (fun _ _ => rfl)

theorem recoveredHeight_congr (L : ℝ) (h : EqOn f g (Icc 0 1)) :
    EqOn (heightExtension L (recoveredInverse f)) (heightExtension L (recoveredInverse g))
      (Ioi (-2)) := by
  rw [recoveredInverse_eq h]
  exact (fun _ _ => rfl)

theorem recoveredHeight_jets_congr (L : ℝ) (h : EqOn f g (Icc 0 1)) (j : ℕ) :
    EqOn (iteratedDeriv j (heightExtension L (recoveredInverse f)))
      (iteratedDeriv j (heightExtension L (recoveredInverse g))) (Ioi (-2)) := by
  rw [recoveredInverse_eq h]
  exact (fun _ _ => rfl)

end TetrationEnergy.Single.Rate
