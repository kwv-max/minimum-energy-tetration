import TetrationEnergy.Single.Height.FlowJets
import TetrationEnergy.Single.Height.JoinHeight
import TetrationEnergy.Single.Height.HeightFlow
import TetrationEnergy.Single.Height.SmoothSpeed
import TetrationEnergy.Single.Height.Heights

/-! A common analytic representative of the inverse on its basic
interval. Only the germ along the interval matters. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

variable {a b L : ℝ} {n : ℕ} {v t : ℝ → ℝ}

structure InverseFlow (v t : ℝ → ℝ) : Prop where
  same : EqOn t (recoveredInverse v) (Icc (-1) 0)
  analytic : AnalyticOnNhd ℝ t (Icc (-1) 0)
  ode : ∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv t y = time v 1 * v (t y)

def flowSeed (v : ℝ → ℝ) : ℝ → ℝ := Classical.epsilon (InverseFlow v)

theorem flowSeed_spec (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    InverseFlow v (flowSeed v) := by
  obtain ⟨s,h₀,h₁,h₂⟩ := Recover.inverse_flow hv ha
  exact Classical.epsilon_spec (show ∃ u, InverseFlow v u from ⟨s,h₀,h₁,h₂⟩)

namespace InverseFlow
variable (p : InverseFlow v t) (hv : Speed a b v)
include p hv

theorem seed : HeightSeed t := (HeightSeed.of_speed hv).congr p.same.symm

theorem maps : MapsTo t (Icc (-1) 0) (Icc 0 1) :=
  fun _ hx => by rw [p.same hx]; exact (Recover.inverse_bijective hv).mapsTo hx

theorem finite (hL : 0 < L) (ha : AnalyticOnNhd ℝ v (Icc 0 1))
    (hf : AdmissibleFunction n L v) :
    ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ (n+1 : ℕ) (heightExtension L t) x := by
  have hs := p.seed hv
  have he := hs.flow_jets p.analytic ha p.ode (hf.julia_jets ha)
  exact (hs.solution hL).contDiffAt hL (HeightSeed.interior_analytic p.analytic L)
    (contDiffAt_join (p.analytic _ (by simp)) (HeightSeed.analytic_forward p.analytic L)
      (hs.sides L).1 (hs.sides L).2 he)

theorem analytic_extension (hL : 0 < L) (ha : AnalyticOnNhd ℝ v (Icc 0 1))
    (hj : ∀ᶠ x in 𝓝 0, v (Real.exp (L*x)) = L * Real.exp (L*x) * v x) :
    AnalyticOnNhd ℝ (heightExtension L t) (Ioi (-2)) := by
  have hs := p.seed hv
  apply (hs.solution hL).analyticAt hL (HeightSeed.interior_analytic p.analytic L)
  apply analyticAt_join (p.analytic _ (by simp)) (HeightSeed.analytic_forward p.analytic L)
    (hs.sides L).1 (hs.sides L).2
  intro j
  have h : JetEq j 0 (fun x => v (Real.exp (L*x))) (fun x => L * Real.exp (L*x) * v x) :=
    JetEq.of_eventuallyEq hj
  exact hs.flow_jets p.analytic ha p.ode h j (Nat.le_succ _)

end InverseFlow

theorem heightExtension_congr {s : ℝ → ℝ} (hL : 0 < L) (ht : HeightSeed t)
    (he : EqOn t s (Icc (-1) 0)) :
    EqOn (heightExtension L t) (heightExtension L s) (Ioi (-2)) :=
  heightExtension_unique hL (fun _ hx => (heightExtension_base _ hx).trans (he hx))
    (ht.solution hL).step

theorem kneser_speed_admissible (hl : L = Real.log 2 ∨ L = 1) (n : ℕ) :
    AdmissibleFunction n L (kneserSpeed L) :=
  (admissibleFunction_iff_julia_jets (kneser_speed_analytic hl)).mpr
    ⟨(kneser_speed_endpoints hl).1,JetEq.of_eventuallyEq (kneser_speed_julia hl)⟩

end TetrationEnergy.Single
