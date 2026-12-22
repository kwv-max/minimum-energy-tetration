import TetrationEnergy.Single.Band.BandShape
import TetrationEnergy.Single.Welding.WeldData

/-! The global strip coordinates for bases 2 and e.
No numerical estimates or additional regularity need to be supplied. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Set Weld Fixed
open scoped Real

variable {L c : ℝ} {u : Cb}

theorem data_two (p : Outside (Real.log 2) u c) :
    Data (Real.log 2) u c (spanT (Real.log 2) u c) 0.0594 :=
  two_data p (Ioo_subset_Icc_self p.axis_two.height) (Ioo_subset_Icc_self p.axis_two.span)
    (p.span_point two)

theorem data_e (p : Outside 1 u c) :
    Data 1 u c (spanT 1 u c) 0.0974 :=
  e_data p (Ioo_subset_Icc_self p.axis_e.height) (Ioo_subset_Icc_self p.axis_e.span)
    (p.span_point e)

theorem shape_two (p : Outside (Real.log 2) u c) :
    Orbit.Shape (Real.log 2) (spanT (Real.log 2) u c) (extended (Real.log 2) u c) :=
  (data_two p).shape (Or.inl ⟨rfl,rfl,Ioo_subset_Icc_self p.axis_two.midpoint⟩)

theorem shape_e (p : Outside 1 u c) :
    Orbit.Shape 1 (spanT 1 u c) (extended 1 u c) :=
  (data_e p).shape (Or.inr ⟨rfl,rfl,Ioo_subset_Icc_self p.axis_e.midpoint⟩)

theorem compatible_two (p : Outside (Real.log 2) u c) :
    Maps.Compatible (Real.log 2) (spanT (Real.log 2) u c)
      (χ (Real.log 2) u c) (extended (Real.log 2) u c) :=
  (data_two p).compatible

theorem compatible_e (p : Outside 1 u c) :
    Maps.Compatible 1 (spanT 1 u c) (χ 1 u c) (extended 1 u c) :=
  (data_e p).compatible

theorem exists_coordinate (h : L = Real.log 2 ∨ L = 1) :
    ∃ u c, Outside L u c ∧ Orbit.Shape L (spanT L u c) (extended L u c) ∧
      Maps.Compatible L (spanT L u c) (χ L u c) (extended L u c) := by
  rcases h with rfl|rfl
  · obtain ⟨v,b,p⟩ := outside_exists two
    exact ⟨v,b,p,shape_two p,compatible_two p⟩
  obtain ⟨v,b,p⟩ := outside_exists e
  exact ⟨v,b,p,shape_e p,compatible_e p⟩

end TetrationEnergy.Single.Band
