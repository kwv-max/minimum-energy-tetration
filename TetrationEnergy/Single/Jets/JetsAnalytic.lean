import TetrationEnergy.Single.Jets.JetsKernel
import TetrationEnergy.Single.Estimates.WeakConvergence
import Mathlib.Analysis.Complex.RealDeriv

/-! A locally uniform complex limit controls every interval derivative,
including the one-sided derivatives at 0 and 1. No choice of real
extension away from the segment enters the statement. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {S : Set ℂ} {H : ℂ → ℂ}

private theorem iterated_complex_diff (hS : IsOpen S) (h : DifferentiableOn ℂ H S) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j H) S := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv hS

private theorem iterated_complex_limit (hS : IsOpen S) {G : ℕ → ℂ → ℂ}
    (ha : TendstoLocallyUniformlyOn G H atTop S) (hg : ∀ n, DifferentiableOn ℂ (G n) S)
    (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (G n)) (iteratedDeriv j H) atTop S := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun n => iterated_complex_diff hS (hg n) j) hS

theorem real_interval_jet (hS : IsOpen S) (hm : MapsTo Complex.ofReal (Icc 0 1) S)
    (hh : DifferentiableOn ℂ H S) {g : ℝ → ℝ}
    (hr : ∀ x ∈ Icc (0:ℝ) 1, g x = (H x).re) (j : ℕ) :
    EqOn (iteratedDerivWithin j g (Icc 0 1)) (fun x => (iteratedDeriv j H x).re) (Icc 0 1) := by
  induction j with
  | zero =>
    intro x hx
    simpa using hr x hx
  | succ j ih =>
    intro x hx
    rw [iteratedDerivWithin_succ,iteratedDeriv_succ]
    have hd := ((iterated_complex_diff hS hh j).differentiableAt
      (hS.mem_nhds (hm hx))).hasDerivAt.real_of_complex
    exact (hd.hasDerivWithinAt.congr ih (ih hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

theorem left_iterated_limit (hS : IsOpen S) (hm : MapsTo Complex.ofReal (Icc 0 1) S)
    {φ : ℕ → ℕ} (d : ∀ i, Data (φ i))
    (ha : TendstoLocallyUniformlyOn (fun i => (d i).A) H atTop S)
    {g : ℝ → ℝ} (hr : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun i => (d i).left x) atTop (𝓝 (g x)))
    (j : ℕ) : TendstoUniformlyOn (fun i => iteratedDeriv j (d i).left)
      (iteratedDerivWithin j g (Icc 0 1)) atTop (Icc 0 1) := by
  have hd (i : ℕ) : DifferentiableOn ℂ (d i).A S := by unfold Data.A; fun_prop
  have he := ha.differentiableOn (Eventually.of_forall hd) hS
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g x = (H x).re := by
    apply tendsto_nhds_unique (hr x hx)
    simpa only [Function.comp_def,real_A,Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (ha.tendsto_at (hm hx))
  have hu := real_interval_jet hS hm he hg j
  have hv (i : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      iteratedDeriv j (d i).left x = (iteratedDeriv j (d i).A x).re := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (by unfold Data.left; fun_prop) hx]
    exact real_interval_jet hS hm (hd i) (g := (d i).left) (fun t _ => by simp [real_A]) j hx
  have ht := iterated_complex_limit hS ha hd j
  have hw := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    isCompact_Icc).mp (ht.comp Complex.ofReal hm Complex.continuous_ofReal.continuousOn)
  have hk := Complex.uniformContinuous_re.comp_tendstoUniformlyOn hw
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hk ε hε] with i hi
  intro x hx
  rw [hu hx,hv i x hx]
  exact hi x hx

end TetrationEnergy.Single

