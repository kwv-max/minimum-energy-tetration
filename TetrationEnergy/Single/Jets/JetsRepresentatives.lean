import TetrationEnergy.Single.Jets.JetsKernel

/-! Identification with continuous representatives of the original weak
derivatives. An arbitrary pointwise version of an L² class need not
converge uniformly, even when the class is zero. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {n j : ℕ} {L : ℝ} {f : ℝ → ℝ}

theorem WeakDerivative.unique_ae {g r : ℝ → ℝ} (hg : WeakDerivative f g)
    (hr : WeakDerivative f r) (mf : MemLp f 2 μ) (mg : MemLp g 2 μ) (mr : MemLp r 2 μ) :
    g =ᵐ[μ] r := by
  have hu := (Sobolev.weakStep_iff_distribution (mf.toLp f) (mg.toLp g)).mpr
    (hg.congr mf.coeFn_toLp.symm mg.coeFn_toLp.symm)
  have hv := (Sobolev.weakStep_iff_distribution (mf.toLp f) (mr.toLp r)).mpr
    (hr.congr mf.coeFn_toLp.symm mr.coeFn_toLp.symm)
  have he := mg.coeFn_toLp
  rw [Sobolev.weakStep_unique hu hv] at he
  exact he.symm.trans mr.coeFn_toLp

/-- The representatives used in the limit are absolutely continuous
for every order strictly below the energy order. -/
theorem AdmissibleFunction.interval_jet_ac (h : AdmissibleFunction n L f) (hj : j ≤ n) :
    AbsolutelyContinuousOnInterval (iteratedDerivWithin j f (Icc 0 1)) 0 1 := by
  obtain ⟨u,_,he,_⟩ := (admissible_iff_primal.mp h).exists
  exact Sobolev.ac_congr (iteratedDerivWithin_congr (n := j) he) (u.derivWithin_ac hj)

/-- Any chain satisfying the distributional tests through order j gives
the same jth derivative class. Only the zeroth function must be identified
with the admissible representative, and even there a.e. agreement suffices. -/
theorem AdmissibleFunction.interval_jet_ae (h : AdmissibleFunction n L f) (hj : j ≤ n)
    (R : ℕ → ℝ → ℝ) (h₀ : R 0 =ᵐ[μ] f) (hm : ∀ i ≤ j, MemLp (R i) 2 μ)
    (hd : ∀ i < j, WeakDerivative (R i) (R (i+1))) :
    R j =ᵐ[μ] iteratedDerivWithin j f (Icc 0 1) := by
  obtain ⟨u,_,he,_⟩ := (admissible_iff_primal.mp h).exists
  have hu (i : ℕ) (hi : i ≤ j) : R i =ᵐ[μ] iteratedDeriv i u.value := by
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      filter_upwards [h₀,ae_restrict_mem measurableSet_Icc] with x hx hxx
      exact hx.trans (he hxx)
    | succ i ih =>
      have hh := (u.weak_derivative (i := i) (by omega)).congr
        (ih (by omega)).symm EventuallyEq.rfl
      exact (hd i hi).unique_ae hh (hm _ (by omega)) (hm _ hi) (u.deriv_mem (by omega))
  have hv : iteratedDeriv j u.value =ᵐ[μ] u.toSobolev.jet j := by
    cases j with
    | zero =>
      rw [iteratedDeriv_zero,Sobolev.jet_zero]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact u.value_eq hx
    | succ j => exact (u.rows_ae (by omega)).trans (u.toSobolev.row_ae hj)
  have hw := (iteratedDerivWithin_congr (n := j) he).trans (u.derivWithin_eq hj)
  refine ((hu j le_rfl).trans hv).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (hw hx).symm

theorem AdmissibleFunction.interval_jet_eq (h : AdmissibleFunction n L f) (hj : j ≤ n)
    (R : ℕ → ℝ → ℝ) (h₀ : R 0 =ᵐ[μ] f) (hm : ∀ i ≤ j, MemLp (R i) 2 μ)
    (hd : ∀ i < j, WeakDerivative (R i) (R (i+1)))
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) (ha : R j =ᵐ[μ] g) :
    EqOn g (iteratedDerivWithin j f (Icc 0 1)) (Icc 0 1) := by
  have ht : ContinuousOn (iteratedDerivWithin j f (Icc 0 1)) (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using (h.interval_jet_ac hj).continuousOn
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (ha.symm.trans (h.interval_jet_ae hj R h₀ hm hd)) hc ht

/-- A continuous representative of a prescribed distributional derivative. -/
def WeakRepresentative (j : ℕ) (f g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ ∃ R : ℕ → ℝ → ℝ, R 0 =ᵐ[μ] f ∧
    (∀ i ≤ j, MemLp (R i) 2 μ) ∧ (∀ i < j, WeakDerivative (R i) (R (i+1))) ∧ R j =ᵐ[μ] g

theorem AdmissibleFunction.representative_iff (h : AdmissibleFunction n L f) (hj : j ≤ n)
    {g : ℝ → ℝ} :
    WeakRepresentative j f g ↔ EqOn g (iteratedDerivWithin j f (Icc 0 1)) (Icc 0 1) := by
  constructor
  · rintro ⟨hc,R,h₀,hm,hd,ha⟩
    exact h.interval_jet_eq hj R h₀ hm hd hc ha
  · intro he
    obtain ⟨R,h₀,hm,hd⟩ := h.1
    have hr : R 0 =ᵐ[μ] f := by rw [h₀]
    have ht : ContinuousOn (iteratedDerivWithin j f (Icc 0 1)) (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using (h.interval_jet_ac hj).continuousOn
    refine ⟨ht.congr he,R,hr,fun i hi => hm i (by omega),fun i hi => hd i (by omega),?_⟩
    refine (h.interval_jet_ae hj R hr (fun i hi => hm i (by omega)) (fun i hi => hd i (by omega))).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (he hx).symm

theorem uniform_of_representatives {u v : ℕ → ℝ → ℝ}
    (hu : ∀ n, AdmissibleFunction n L (u n))
    (ht : TendstoUniformlyOn (fun n => iteratedDerivWithin j (u n) (Icc 0 1))
      f atTop (Icc 0 1)) (hv : ∀ᶠ n in atTop, WeakRepresentative j (u n) (v n)) :
    TendstoUniformlyOn v f atTop (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop j,hv,Metric.tendstoUniformlyOn_iff.mp ht ε hε]
    with n hn hv' ht'
  intro x hx
  rw [((hu n).representative_iff hn).mp hv' hx]
  exact ht' x hx

end TetrationEnergy.Single

