import TetrationEnergy.Single.Rate.Reference.CollarWidth

/-! One extension of the original field supplies both boundary collars. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology Strip
open scoped Real ComplexConjugate

structure Wide (T ν ε : ℝ) (S J V : ℂ → ℂ) : Prop where
  size : ε ∈ Ioc (0:ℝ) 1
  analytic : AnalyticOnNhd ℂ V (collar (-ε) (π+ε))
  basic : ∀ z ∈ closedStrip, V z = S (chi T z)
  symmetry : ∀ z : ℂ, z.re ≠ 0 → V (-conj z) = conj (V z)
  left : ∃ R C : ℝ, R < 0 ∧ 0 < C ∧ ∀ z : ℂ, z.im ∈ Icc (-1) (π+1) → z.re < R →
    ‖V z - J (chi T z)‖ ≤ C * Real.exp (ν*z.re)

variable {T ν : ℝ} {S : ℂ → ℂ}

theorem extend (hT : T ∈ Ioo (0:ℝ) π) (ha : AnalyticOnNhd ℂ S (away T))
    (hs : ∀ w ∈ away T, S (conj w) = conj (S w)) (he : EndExpansion T ν S) :
    ∃ (J V : ℂ → ℂ) (ε : ℝ), AnalyticAt ℂ J (circleMap 0 1 T) ∧
      J (circleMap 0 1 T) = 0 ∧ Wide T ν ε S J V := by
  obtain ⟨J,U,R,C,hj,h₀,hC,hu,he,hb⟩ := he
  let r := min R 0 - 1
  have hr : r < 0 := by unfold r;linarith only [min_le_right R 0]
  have hr' : r < R := by unfold r;linarith only [min_le_left R 0]
  let F := S ∘ chi T
  let G := patch r U F
  have hf : AnalyticOnNhd ℂ F closedStrip :=
    ha.comp (fun _ hz => chi_analytic hT hz) (fun _ hz => chi_mem_away hT hz)
  have hg : AnalyticOnNhd ℂ G closedStrip := patch_analytic hr' hf hu he
  have heq (z : ℂ) (hz : z ∈ closedStrip) : G z = S (chi T z) := patch_eq hr' he hz
  have hgs (z : ℂ) (hz : z ∈ closedStrip) : G (-conj z) = conj (G z) := by
    have hz' : -conj z ∈ closedStrip := by simpa [closedStrip] using hz
    rw [heq z hz,heq _ hz',chi_reflect hT hz,hs _ (chi_mem_away hT hz)]
  obtain ⟨ε,hε,hv⟩ := width (fold_analytic hg hgs)
    (R := -r) (fun _ hx hy => folded_far hr hr' hu hx hy)
  refine ⟨J,fold G,ε,hj,h₀,hε,hv,?_,fun _ hz => fold_reflect _ hz,r,C,hr,hC,?_⟩
  · intro z hz
    rw [fold,reflected,hgs z hz,starRingEnd_self_apply,heq z hz]
    split <;> rfl
  intro z hz hx
  change ‖fold (patch r U F) z - _‖ ≤ _
  rw [(folded_left (F := F) (U := U) hr hx).eq_of_nhds]
  exact hb z hz (hx.trans hr')

end TetrationEnergy.Single.Rate.Collar
