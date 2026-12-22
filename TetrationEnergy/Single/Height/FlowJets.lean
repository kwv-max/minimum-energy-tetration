import TetrationEnergy.Single.Height.FiniteSeam
import TetrationEnergy.Single.Height.Join
import TetrationEnergy.Single.Height.HeightsSolution

/-! A seam for the vector field through order n gives a seam for the
inverse height through order n+1, by uniqueness of the finite ODE jets. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology

variable {n : ℕ} {L c : ℝ} {f g t v : ℝ → ℝ}

theorem JetEq.ode (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hv : AnalyticAt ℝ v (f 0)) (he : f 0 = g 0)
    (h₁ : JetEq n 0 (_root_.deriv f) (v ∘ f)) (h₂ : JetEq n 0 (_root_.deriv g) (v ∘ g)) :
    JetEq (n+1) 0 f g :=
  JetEq.ode_finite hf.contDiffAt hg.contDiffAt hv.contDiffAt he h₁ h₂

namespace HeightSeed
variable (q : HeightSeed t)

theorem analytic_forward (ha : AnalyticOnNhd ℝ t (Icc (-1) 0)) (L : ℝ) :
    AnalyticAt ℝ (fun x => Real.exp (L*t (x-1))) 0 := by
  have hu : AnalyticAt ℝ (fun x => t (x-1)) 0 :=
    (ha _ (by norm_num : (0:ℝ)-1 ∈ Icc (-1) 0)).comp (f := fun x : ℝ => x-1)
      (show AnalyticAt ℝ (fun x : ℝ => x-1) 0 from analyticAt_id.sub analyticAt_const)
  exact (analyticAt_const.mul hu).rexp

include q

theorem flow_jets (ha : AnalyticOnNhd ℝ t (Icc (-1) 0))
    (hv : AnalyticOnNhd ℝ v (Icc 0 1))
    (hd : ∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv t y = c * v (t y))
    (hj : JetEq n 0 (fun x => v (Real.exp (L*x))) (fun x => L * Real.exp (L*x) * v x)) :
    JetEq (n+1) 0 t (fun x => Real.exp (L*t (x-1))) :=
  finite_flow_jets q.neg_one q.zero (fun _ hx => (ha _ hx).contDiffAt)
    (fun _ hx => (hv _ hx).contDiffAt) hd hj

theorem sides (L : ℝ) :
    heightExtension L t =ᶠ[𝓝[≤] 0] t ∧
    heightExtension L t =ᶠ[𝓝[≥] 0] (fun x => Real.exp (L*t (x-1))) := by
  constructor
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with x hx hx'
    exact heightExtension_base _ ⟨le_of_lt hx,hx'⟩
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx hx'
    have h : x ∈ Icc (((1:ℕ):ℝ)-1) ((1:ℕ):ℝ) := by
      simpa using (show x ∈ Icc 0 (1:ℝ) from ⟨hx',le_of_lt hx⟩)
    simpa using heightExtension_forward L q.neg_one q.zero 1 h

omit q in
theorem interior_analytic (ha : AnalyticOnNhd ℝ t (Icc (-1) 0)) (L : ℝ)
    (x : ℝ) (hx : x ∈ Ioo (-1) 0) : AnalyticAt ℝ (heightExtension L t) x := by
  apply (ha x (Ioo_subset_Icc_self hx)).congr
  filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
  exact (heightExtension_base L (Ioo_subset_Icc_self hy)).symm

end HeightSeed
end TetrationEnergy.Single
