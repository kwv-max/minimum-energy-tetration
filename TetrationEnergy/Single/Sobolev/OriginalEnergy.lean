import TetrationEnergy.Single.Jets.JetsRepresentatives

/-! For the continuous representative, the literal derivative integral is
the energy of every distributional derivative witness. No endpoint matching
or normalization is required. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {n i : ℕ} {f : ℝ → ℝ}

/-- Identify every derivative through the energy order, for any weak
derivative chain. Almost-everywhere agreement at order zero is enough. -/
theorem iteratedDeriv_ae_weak (hc : ContinuousOn f (Icc 0 1)) (D : ℕ → ℝ → ℝ)
    (h₀ : D 0 =ᵐ[μ] f) (hm : ∀ j ≤ n+1, MemLp (D j) 2 μ)
    (hd : ∀ j < n+1, WeakDerivative (D j) (D (j+1))) (hi : i ≤ n+1) :
    iteratedDeriv i f =ᵐ[μ] D i := by
  cases i with
  | zero => simpa using h₀.symm
  | succ i =>
    obtain ⟨c,u,hu⟩ := InSobolev.iff_integrated.mp
      (show InSobolev (n+1) (D 0) from ⟨D,rfl,hm,hd⟩)
    have hrow (j : ℕ) (hj : j ≤ n) : D (j+1) =ᵐ[μ] ⇑(u.row j) := by
      induction j with
      | zero =>
        have h := ((Sobolev.weakStep_iff_distribution _ _).mp
          (Sobolev.integrated_weak c (u.row 0))).congr hu.symm EventuallyEq.rfl
        exact (hd 0 (Nat.succ_pos _)).unique_ae h (hm 0 (Nat.zero_le _))
          (hm 1 (by omega)) (Lp.memLp _)
      | succ j ih =>
        have h := ((Sobolev.weakStep_iff_distribution _ _).mp
          (u.weak_next hj)).congr (ih (by omega)).symm EventuallyEq.rfl
        exact (hd (j+1) (by omega)).unique_ae h (hm _ (by omega))
          (hm _ (by omega)) (Lp.memLp _)
    have hs := u.toPrimal.shifted_ae c
    rw [Sobolev.toSobolev_toPrimal] at hs
    have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one (h₀.symm.trans (hu.trans hs))
      hc (u.toPrimal.shifted_continuous c)
    have hj := u.toPrimal.rows_ae (i := i) (by omega)
    rw [Sobolev.toSobolev_toPrimal] at hj
    refine EventuallyEq.trans ?_ (hj.trans (hrow i (by omega)).symm)
    filter_upwards [Sobolev.ae_inside] with x hx
    have hx' : f =ᶠ[𝓝 x] u.toPrimal.shifted c := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      exact he hy
    exact (hx'.iteratedDeriv (i+1)).eq_of_nhds.trans
      (iteratedDeriv_const_add (Nat.succ_pos i) (c-1))

/-- The integral used in the minimization problem equals the weak
energy, independently of the choice of the witness in `InSobolev`. -/
theorem derivativeEnergy_eq_weak (hc : ContinuousOn f (Icc 0 1)) (D : ℕ → ℝ → ℝ)
    (h₀ : D 0 = f) (hm : ∀ j ≤ n+1, MemLp (D j) 2 μ)
    (hd : ∀ j < n+1, WeakDerivative (D j) (D (j+1))) :
    derivativeEnergy n f = ∫ x in (0:ℝ)..1, (D (n+1) x)^2 := by
  rw [derivativeEnergy,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [iteratedDeriv_ae_weak hc D (by rw [h₀]) hm hd le_rfl] with x hx
  rw [hx]

theorem derivativeEnergy_eq_weak_norm (hc : ContinuousOn f (Icc 0 1)) (D : ℕ → ℝ → ℝ)
    (h₀ : D 0 = f) (hm : ∀ j ≤ n+1, MemLp (D j) 2 μ)
    (hd : ∀ j < n+1, WeakDerivative (D j) (D (j+1))) :
    derivativeEnergy n f = ‖(hm (n+1) le_rfl).toLp (D (n+1))‖^2 := by
  rw [derivativeEnergy_eq_weak hc D h₀ hm hd,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hm (n+1) le_rfl).coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,pow_two]

/-- Minimizing the ordinary derivative integral on continuous representatives
is exactly minimizing the weak derivative integral for arbitrary witnesses. -/
theorem minimizingFunction_iff_weak {L : ℝ} :
    MinimizingFunction n L f ↔ AdmissibleFunction n L f ∧
      ∀ D : ℕ → ℝ → ℝ, D 0 = f → (∀ i ≤ n+1, MemLp (D i) 2 μ) →
        (∀ i < n+1, WeakDerivative (D i) (D (i+1))) →
      ∀ g, AdmissibleFunction n L g →
      ∀ E : ℕ → ℝ → ℝ, E 0 = g → (∀ i ≤ n+1, MemLp (E i) 2 μ) →
        (∀ i < n+1, WeakDerivative (E i) (E (i+1))) →
        (∫ x in (0:ℝ)..1, (D (n+1) x)^2) ≤ ∫ x in (0:ℝ)..1, (E (n+1) x)^2 := by
  constructor
  · rintro ⟨hf,hm⟩
    refine ⟨hf,?_⟩
    intro D hD mD dD g hg E hE mE dE
    rw [← derivativeEnergy_eq_weak hf.2.1 D hD mD dD,← derivativeEnergy_eq_weak hg.2.1 E hE mE dE]
    exact hm g hg
  · rintro ⟨hf,hm⟩
    refine ⟨hf,?_⟩
    intro g hg
    obtain ⟨D,hD,mD,dD⟩ := hf.1
    obtain ⟨E,hE,mE,dE⟩ := hg.1
    rw [derivativeEnergy_eq_weak hf.2.1 D hD mD dD,derivativeEnergy_eq_weak hg.2.1 E hE mE dE]
    exact hm D hD mD dD g hg E hE mE dE

end TetrationEnergy.Single

