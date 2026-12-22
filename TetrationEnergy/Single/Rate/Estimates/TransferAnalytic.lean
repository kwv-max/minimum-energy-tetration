import TetrationEnergy.Single.Rate.Estimates.Compact
import TetrationEnergy.Single.Jets.JetsWeak

/-! Derivative estimates for the left Taylor polynomials.
Taking derivatives commutes with a locally uniform limit of the
rescaled differences on an open set containing the real interval. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

private theorem iterated_limit_zero {R : Set ℂ} (hR : IsOpen R) {F : ℕ → ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (F i) R)
    (ha : TendstoLocallyUniformlyOn F 0 atTop R) (j : ℕ) :
    (∀ i, DifferentiableOn ℂ (iteratedDeriv j (F i)) R) ∧
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv j (F i)) 0 atTop R := by
  induction j with
  | zero => simpa using And.intro hf ha
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    refine ⟨fun i => (ih.1 i).deriv hR,?_⟩
    simpa [Function.comp_def] using ih.2.deriv (Eventually.of_forall ih.1) hR

theorem left_jet_vanish {R : Set ℂ} (hR : IsOpen R)
    (hm : MapsTo Complex.ofReal (Icc (0:ℝ) 1) R)
    (hH : DifferentiableOn ℂ H R) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (ha : TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).A z - H z)) 0 atTop R)
    (j : ℕ) :
    TendstoUniformlyOn (fun i x => c i * (iteratedDeriv j (v i).left x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  let F (i : ℕ) (z : ℂ) := (c i:ℂ)*((v i).A z - H z)
  have hd (i : ℕ) : DifferentiableOn ℂ (v i).A R := by unfold Data.A; fun_prop
  have hf (i : ℕ) : DifferentiableOn ℂ (F i) R :=
    (differentiableOn_const _).mul ((hd i).sub hH)
  have ht := (iterated_limit_zero hR hf ha j).2
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (ht.comp Complex.ofReal hm Complex.continuous_ofReal.continuousOn)
  have hg := real_interval_jet hR hm hH (g := fun x => D 0 / D x)
    (fun x hx => by rw [hr x hx,Complex.ofReal_re]) j
  have hv (i : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      iteratedDeriv j (v i).left x = (iteratedDeriv j (v i).A x).re := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (by unfold Data.left; fun_prop) hx]
    exact real_interval_jet hR hm (hd i) (g := (v i).left) (fun t _ => by simp [real_A]) j hx
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi
  intro x hx
  have he : (iteratedDeriv j (F i) x).re =
      c i * (iteratedDeriv j (v i).left x -
        iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x) := by
    rw [hg hx,hv i x hx]
    unfold F
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub
      ((hd i).analyticOnNhd hR _ (hm hx)).contDiffAt (hH.analyticOnNhd hR _ (hm hx)).contDiffAt]
    simp
  rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,← he]
  apply (Complex.abs_re_le_norm _).trans_lt
  simpa only [Function.comp_apply,Pi.zero_apply,dist_zero_left] using hi x hx

end TetrationEnergy.Single.Rate

