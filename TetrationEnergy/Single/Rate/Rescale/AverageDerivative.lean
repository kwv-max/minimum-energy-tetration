import TetrationEnergy.Single.Rate.Rescale.AverageLimit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the tilted average

On a compact rectangle in the two real parameters the complex
derivative is uniformly bounded. Differentiating under the integral
and then applying the fundamental theorem along the segment yields an
exact formula involving only the jump between the endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology MeasureTheory
variable {D : ℂ} {R : ℝ} {f : ℂ → ℂ}

private theorem tilted_deriv_integral
    (ha : ∀ x : ℝ, x < R → ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f ((x:ℂ) + (t:ℂ)*D))
    (x : ℝ) (hx : x < R) :
    HasDerivAt (tilted D f) (∫ t in (0:ℝ)..1, deriv f ((x:ℂ) + (t:ℂ)*D)) x := by
  let s := Icc (x-1) ((x+R)/2)
  let γ := fun (y t : ℝ) => (y:ℂ) + (t:ℂ)*D
  let F := fun (y t : ℝ) => f (γ y t)
  let G := fun (y t : ℝ) => deriv f (γ y t)
  let μ := volume.restrict (Icc (0:ℝ) 1)
  have hs : s ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hR (y : ℝ) (hy : y ∈ s) : y < R := hy.2.trans_lt (by linarith)
  have hF (y : ℝ) (hy : y ∈ s) : ContinuousOn (F y) (Icc (0:ℝ) 1) := by
    intro t ht
    have hc : Continuous (γ y) := by unfold γ; fun_prop
    exact ((ha y (hR y hy) t ht).continuousAt.comp_of_eq (hc.continuousAt (x := t)) rfl).continuousWithinAt
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (s ×ˢ Icc (0:ℝ) 1) := by
    intro p hp
    have hc : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) := by unfold γ; fun_prop
    exact ((ha p.1 (hR _ hp.1) p.2 hp.2).deriv.continuousAt.comp_of_eq
      (hc.continuousAt (x := p)) rfl).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    (eventually_mem_set.mpr hs).mono fun y hy =>
      (hF y hy).aestronglyMeasurable measurableSet_Icc
  have hGx : ContinuousOn (G x) (Icc (0:ℝ) 1) := by
    intro t ht
    have hc : Continuous (γ x) := by unfold γ; fun_prop
    exact ((ha x hx t ht).deriv.continuousAt.comp_of_eq (hc.continuousAt (x := t)) rfl).continuousWithinAt
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖G y t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact fun y hy => hM (y,t) ⟨hy,ht⟩
  have hd : ∀ᵐ t ∂μ, ∀ y ∈ s, HasDerivAt (fun z => F z t) (G y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro y hy
    have h := ((ha y (hR _ hy) t ht).differentiableAt.hasDerivAt.comp
      (y:ℂ) ((hasDerivAt_id' (y:ℂ)).add_const ((t:ℂ)*D))).comp_ofReal
    simpa only [Function.comp_apply,mul_one] using! h
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := G) (bound := fun _ => M) hs hm
    (hF x (mem_of_mem_nhds hs)).integrableOn_Icc (hGx.aestronglyMeasurable measurableSet_Icc)
    hbound continuousOn_const.integrableOn_Icc hd
  unfold tilted
  simp only [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact hi.2

theorem tilted_hasDerivAt (hd : D ≠ 0)
    (ha : ∀ x : ℝ, x < R → ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f ((x:ℂ) + (t:ℂ)*D))
    (x : ℝ) (hx : x < R) :
    HasDerivAt (tilted D f) ((f ((x:ℂ)+D) - f x)/D) x := by
  let γ := fun t : ℝ => (x:ℂ) + (t:ℂ)*D
  have hg : Continuous γ := by unfold γ; fun_prop
  have hG : ContinuousOn (fun t => deriv f (γ t)) (Icc (0:ℝ) 1) :=
    fun t ht => ((ha x hx t ht).deriv.continuousAt.comp_of_eq (hg.continuousAt (x := t)) rfl).continuousWithinAt
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (γ t)) (deriv f (γ t)*D) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hc : HasDerivAt (fun z : ℂ => (x:ℂ) + z*D) D (t:ℂ) := by
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const D).const_add (x:ℂ))
    exact ((ha x hx t ht).differentiableAt.hasDerivAt.comp (t:ℂ) hc).comp_ofReal
  apply (tilted_deriv_integral ha x hx).congr_deriv
  rw [eq_div_iff hd,← intervalIntegral.integral_mul_const]
  simpa [γ] using! intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((hG.intervalIntegrable_of_Icc (μ := volume) zero_le_one).mul_const D)

end TetrationEnergy.Single.Rate
