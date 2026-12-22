import TetrationEnergy.Single.Convergence
import Mathlib.Analysis.Complex.MeanValue

/-!
Write the exterior coordinate as Z(1/z) = U(z)/z. The denominator
V(z) = z Z'(1/z) sqrt(D_e(1/z)) has V(0) = U(0) = κ.
Removing the pole explicitly permits the ordinary disk mean value theorem.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric
variable {n : ℕ} {κ L : ℝ} {U V : ℂ → ℂ} {N : Gauge}

def reflected (d : Data n) (U V : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z^(n+1) + ∑ j : Fin (n+1), (d.coeff j : ℂ)*U z^(j.val+1)*z^(n-j.val)) / V z

theorem reflected_eq (d : Data n) (U V : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    reflected d U V z = z^(n+1) * d.A (U z/z) / V z := by
  rw [reflected, Data.A, mul_add, mul_one,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow,show z^(n+1) = z^(n-j.val)*z^(j.val+1) by rw [←pow_add]; congr 1; omega]
  field_simp

theorem reflected_zero (d : Data n) (hk : 0 < κ) (hu : U 0 = κ) (hv : V 0 = κ) :
    reflected d U V 0 = (d.coeff (Fin.last n) : ℂ) * (κ:ℂ)^n := by
  have h : (κ:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [reflected, Finset.sum_eq_single (Fin.last n)]
  · simp [hu,hv,pow_succ]
    field_simp
  · intro j _ hj
    have hne : n - j.val ≠ 0 := by
      have : j.val ≠ n := fun he => hj (Fin.ext he)
      omega
    simp [zero_pow hne]
  · simp

theorem reflected_diff (d : Data n)
    (hu : DifferentiableOn ℂ U (ball 0 1)) (hv : DifferentiableOn ℂ V (ball 0 1))
    (hn : ∀ z ∈ ball (0:ℂ) 1, V z ≠ 0) :
    DifferentiableOn ℂ (reflected d U V) (ball 0 1) := by
  unfold reflected
  refine DifferentiableOn.div ?_ hv hn
  fun_prop

theorem mean_dominates {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ‖f 0‖ ≤ Real.circleAverage (fun z => ‖f z‖) 0 r := by
  have ha : DiffContOnCl ℂ f (ball 0 |r|) :=
    hf.diffContOnCl_ball (closedBall_subset_ball (by rwa [abs_of_pos hr]))
  rw [← ha.circleAverage,Real.circleAverage_def,Real.circleAverage_def,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
    (by positivity)) (by positivity)

theorem reflected_bound (d : Data n) (hk : 0 < κ) (hu : U 0 = κ) (hv : V 0 = κ)
    (hU : DifferentiableOn ℂ U (ball 0 1)) (hV : DifferentiableOn ℂ V (ball 0 1))
    (hn : ∀ z ∈ ball (0:ℂ) 1, V z ≠ 0) {B : ℝ}
    (hB : Tendsto (fun r => Real.circleAverage (fun z => ‖reflected d U V z‖) 0 r)
      (𝓝[<] (1:ℝ)) (𝓝 B)) :
    κ^n * |d.coeff (Fin.last n)| ≤ B := by
  apply ge_of_tendsto hB
  filter_upwards [self_mem_nhdsWithin,
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have h := mean_dominates hr' hr (reflected_diff d hU hV hn)
  rw [reflected_zero d hk hu hv,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk,mul_comm] at h
  exact h

open MeasureTheory Real

theorem mean_le_rms {g p : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg : IntervalIntegrable g volume 0 t) (hp : IntervalIntegrable p volume 0 t)
    (hb : ∀ᵐ x : ℝ, (g x)^2 ≤ p x) :
    t⁻¹ * (∫ x in (0:ℝ)..t, g x) ≤ Real.sqrt (t⁻¹ * ∫ x in (0:ℝ)..t, p x) := by
  let a := t⁻¹ * ∫ x in (0:ℝ)..t, g x
  have hi := intervalIntegral.integral_mono_ae ht.le (hg.const_mul (2*a))
    (hp.add (intervalIntegrable_const (c := a^2))) (by
      filter_upwards [hb] with x hx
      nlinarith [sq_nonneg (g x - a)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hp intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero,smul_eq_mul] at hi
  have he : (∫ x in (0:ℝ)..t, g x) = a*t := by unfold a; field_simp
  rw [he] at hi
  apply Real.le_sqrt_of_sq_le
  change a^2 ≤ t⁻¹ * _
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  change a^2*t ≤ _
  linarith

def traceDensity (L T : ℝ) (X : ℂ → ℂ) (d : Data n) (t : ℝ) :=
  let z := circleMap 0 1 (-t)
  let a := circleMap 0 1 T
  let b := circleMap 0 1 (-T)
  (‖pull d.A X z‖^2 + ‖pull d.B (image L X) z‖^2) / ‖(z-a)*(z-b)‖

def traceGauge (L T : ℝ) (X : ℂ → ℂ) : Gauge := fun _ d =>
  Real.sqrt ((2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, traceDensity L T X d t)

def radial (d : Data n) (U V : ℂ → ℂ) (r t : ℝ) :=
  ‖reflected d U V (circleMap 0 r t)‖

theorem radial_limit (d : Data n) (hu : DifferentiableOn ℂ U (ball 0 1))
    (hv : DifferentiableOn ℂ V (ball 0 1)) (hn : ∀ z ∈ ball (0:ℂ) 1, V z ≠ 0)
    (g b : ℝ → ℝ) (hbi : IntervalIntegrable b volume 0 (2*π))
    (hb : ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ᵐ t : ℝ, radial d U V r t ≤ b t)
    (hl : ∀ᵐ t : ℝ, Tendsto (fun r => radial d U V r t) (𝓝[<] (1:ℝ)) (𝓝 (g t))) :
    Tendsto (fun r => Real.circleAverage (fun z => ‖reflected d U V z‖) 0 r)
      (𝓝[<] (1:ℝ)) (𝓝 ((2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, g t)) := by
  have hm : ∀ᶠ r in 𝓝[<] (1:ℝ), Continuous (radial d U V r) := by
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with r hr hr'
    apply Continuous.norm
    refine (reflected_diff d hu hv hn).continuousOn.comp_continuous
      (continuous_circleMap _ _) ?_
    intro t
    simpa [mem_ball,abs_of_pos hr'] using (show r < 1 from hr)
  have he := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := radial d U V) (f := g) (l := 𝓝[<] (1:ℝ)) b
    (hm.mono fun _ h => h.aestronglyMeasurable) (by
      filter_upwards [hb] with r hr
      filter_upwards [hr] with t ht
      intro _
      simpa [radial] using ht) hbi (by
      filter_upwards [hl] with t ht
      exact fun _ => ht)
  exact he.const_mul _

/-- Geometric input at the two arcs. No Laurent or coefficient bound. -/
def RadialTrace (L κ T : ℝ) (X U V : ℂ → ℂ) : Prop :=
  U 0 = κ ∧ V 0 = κ ∧ DifferentiableOn ℂ U (ball 0 1) ∧
  DifferentiableOn ℂ V (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, V z ≠ 0) ∧
  ∀ᶠ n in atTop, ∃ g b : ℝ → ℝ,
    IntervalIntegrable g volume 0 (2*π) ∧ IntervalIntegrable b volume 0 (2*π) ∧
    IntervalIntegrable (traceDensity L T X (polyData n L)) volume 0 (2*π) ∧
    (∀ᵐ t : ℝ, (g t)^2 ≤ traceDensity L T X (polyData n L) t) ∧
    (∀ᶠ r in 𝓝[<] (1:ℝ), ∀ᵐ t : ℝ, radial (polyData n L) U V r t ≤ b t) ∧
    (∀ᵐ t : ℝ, Tendsto (fun r => radial (polyData n L) U V r t) (𝓝[<] (1:ℝ)) (𝓝 (g t)))

theorem exterior_of_trace {T : ℝ} {X : ℂ → ℂ} (hk : 1 < κ) (h : RadialTrace L κ T X U V) :
    Exterior L κ (traceGauge L T X) := by
  obtain ⟨hu,hv,hU,hV,hn,ht⟩ := h
  filter_upwards [ht] with n ht'
  obtain ⟨g,b,hg,hb,hi,hm,hd,hl⟩ := ht'
  exact (reflected_bound (polyData n L) (zero_lt_one.trans hk) hu hv hU hV hn
    (radial_limit _ hU hV hn g b hb hd hl)).trans (mean_le_rms (by positivity) hg hi hm)

theorem single_uniform_of_trace {T : ℝ} {X : ℂ → ℂ}
    (hL : 0 < L) (hk : 1 < κ) (α : ℝ → ℝ) (hd : ∀ x ∈ Icc (0:ℝ) 1, deriv α x ≠ 0)
    (hc : CompactLift L κ (traceGauge L T X) (deriv α))
    (hs : StripEstimates L κ (traceGauge L T X)) (ht : RadialTrace L κ T X U V) :
    TendstoUniformlyOn (fun n => (best n L).value)
      (fun x => deriv α 0 / deriv α x) atTop (Icc 0 1) :=
  single_uniform_of_charts hL hk α hd hc hs (exterior_of_trace hk ht)

end TetrationEnergy.Single
