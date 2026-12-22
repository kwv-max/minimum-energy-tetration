import TetrationEnergy.Single.Sobolev.SobolevWeak
import TetrationEnergy.Single.Sobolev.SobolevSeam

/-! Single-order minimization on the weak Sobolev space. Here k = n+1.
The problem is stated both for normalized L² classes and for actual continuous
representatives on the closed interval. No constraints refer to the integral
coordinates, and the latter objective is the literal integral of the squared
kth derivative. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology
variable {n : ℕ} {L : ℝ} {f g : ℝ → ℝ}

namespace Sobolev

def IsMinimum (u : Sobolev n) (L : ℝ) : Prop :=
  u.matches L ∧ ∀ v : Sobolev n, v.matches L → u.energy ≤ v.energy

theorem isMinimum_iff (u : Sobolev n) (L : ℝ) :
    u.IsMinimum L ↔ u.toPrimal.IsMinimum L := by
  unfold IsMinimum Primal.IsMinimum
  rw [matches_iff,energy_eq_primal]
  apply and_congr_right
  intro _
  constructor
  · intro h w hw
    have hm : w.toSobolev.matches L :=
      (matches_iff _ _).mpr (by simpa only [Primal.toPrimal_toSobolev] using hw)
    simpa only [energy_eq_primal,Primal.toPrimal_toSobolev] using h _ hm
  · intro h v hv
    rw [energy_eq_primal]
    exact h v.toPrimal ((v.matches_iff L).mp hv)

theorem minimum_unique (n : ℕ) (hL : 0 < L) :
    ∃! u : Sobolev n, u.IsMinimum L := by
  refine ⟨(minimizer n L).toSobolev,?_,?_⟩
  · dsimp only
    rw [isMinimum_iff,Primal.toPrimal_toSobolev]
    exact is_minimizer n hL
  · intro v hv
    rw [← v.toSobolev_toPrimal, (primal_unique n hL).unique
      ((isMinimum_iff _ _).mp hv) (is_minimizer n hL)]

end Sobolev

/-- Continuous representative of an admissible weak Sobolev function.
The matching polynomials use actual one-sided derivatives of f. -/
def AdmissibleFunction (n : ℕ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  InSobolev (n+1) f ∧ ContinuousOn f (Icc 0 1) ∧ f 0 = 1 ∧
    ∀ j : ℕ, j ≤ n → iteratedDeriv j (intervalError n f L) 0 = 0

def derivativeEnergy (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (iteratedDeriv (n+1) f x)^2

def MinimizingFunction (n : ℕ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  AdmissibleFunction n L f ∧
    ∀ g, AdmissibleFunction n L g → derivativeEnergy n f ≤ derivativeEnergy n g

theorem intervalError_congr (n : ℕ) (L : ℝ) (h : EqOn f g (Icc 0 1)) :
    intervalError n f L = intervalError n g L := by
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) :
      intervalTaylor n f t z = intervalTaylor n g t z := by
    unfold intervalTaylor
    rw [h ht]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_congr (n := j+1) h ht]
  funext x
  rw [intervalError,intervalError,he 0 (by simp),he 1 (by simp)]

theorem derivativeEnergy_congr (n : ℕ) (h : EqOn f g (Icc 0 1)) :
    derivativeEnergy n f = derivativeEnergy n g := by
  unfold derivativeEnergy
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [Sobolev.ae_inside] with x hx
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact h hy
  rw [(he.iteratedDeriv (n+1)).eq_of_nhds]

theorem Primal.admissible_iff (u : Primal n) (L : ℝ) :
    AdmissibleFunction n L u.value ↔ u.matches L := by
  have h0 : u.value 0 = 1 :=
    (u.value_eq (left_mem_Icc.mpr zero_le_one)).trans u.toSobolev.value_zero
  rw [AdmissibleFunction,Primal.error_eq,and_iff_right u.inSobolev,
    and_iff_right u.contDiff.continuousOn,and_iff_right h0]
  rfl

/-- Exact equivalence of admissible functions and coordinates, with pointwise
recovery and preservation of the objective. -/
theorem admissible_iff_primal :
    AdmissibleFunction n L f ↔
      ∃! u : Primal n, u.matches L ∧ EqOn f u.value (Icc 0 1) ∧ derivativeEnergy n f = u.energy := by
  constructor
  · rintro ⟨hs,hc,h0,hm⟩
    obtain ⟨u,he,hu⟩ := (InSobolev.iff_unique_of_left hc h0).mp hs
    rw [intervalError_congr n L he,u.error_eq] at hm
    exact ⟨u,⟨hm,he,(derivativeEnergy_congr n he).trans u.energy_integral.symm⟩,
      fun v hv => hu v hv.2.1⟩
  · rintro ⟨u,⟨hm,he,_⟩,_⟩
    obtain ⟨_,hc,h0,h⟩ := (u.admissible_iff L).mpr hm
    have hc' := hc.congr he
    have h0' := (he (left_mem_Icc.mpr zero_le_one)).trans h0
    rw [← intervalError_congr n L he] at h
    refine ⟨(InSobolev.iff_unique_of_left hc' h0').mpr ?_,hc',h0',h⟩
    refine ⟨u,he,fun v hv => Primal.eq_of_value_ae ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hv ht).symm.trans (he ht)

/-- The unique minimum in Hᵏ, stated directly in terms of weak derivative tests
and the energy integral. Functions on ℝ are compared on the closed unit interval. -/
theorem minimizingFunction_iff (hL : 0 < L) :
    MinimizingFunction n L f ↔ EqOn f (minimizer n L).value (Icc 0 1) := by
  constructor
  · rintro ⟨hf,hmin⟩
    obtain ⟨u,⟨hu,he,hE⟩,_⟩ := admissible_iff_primal.mp hf
    have hm : u.IsMinimum L := by
      refine ⟨hu,?_⟩
      intro v hv
      rw [← hE,v.energy_integral]
      exact hmin _ ((v.admissible_iff L).mpr hv)
    rwa [← (primal_unique n hL).unique hm (is_minimizer n hL)]
  · intro he
    have hm := is_minimizer n hL
    have hE : derivativeEnergy n f = (minimizer n L).energy :=
      (derivativeEnergy_congr n he).trans (minimizer n L).energy_integral.symm
    refine ⟨admissible_iff_primal.mpr ?_,?_⟩
    · refine ⟨minimizer n L,⟨hm.1,he,hE⟩,fun v hv => Primal.eq_of_value_ae ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hv.2.1 ht).symm.trans (he ht)
    · intro g hg
      obtain ⟨v,⟨hv,_,hV⟩,_⟩ := admissible_iff_primal.mp hg
      rw [hE,hV]
      exact hm.2 v hv

theorem weak_minimum (n : ℕ) (hL : 0 < L) :
    MinimizingFunction n L (minimizer n L).value ∧
    ∀ f, MinimizingFunction n L f → EqOn f (minimizer n L).value (Icc 0 1) :=
  ⟨(minimizingFunction_iff hL).mpr (fun _ _ => rfl),fun _ => (minimizingFunction_iff hL).mp⟩

/-- Both endpoint polynomials really have the one-sided derivatives of the function. -/
theorem Primal.endpoint_jets (u : Primal n) (i : ℕ) (hi : i ≤ n) :
    iteratedDeriv i u.left 0 = iteratedDerivWithin i u.value (Icc 0 1) 0 ∧
    iteratedDeriv i u.right 1 = iteratedDerivWithin i u.value (Icc 0 1) 1 := by
  have hl : u.toSobolev.polynomial 0 = u.left := by
    rw [Sobolev.polynomial_left,Primal.toPrimal_toSobolev]
  have hr : u.toSobolev.polynomial 1 = u.right := by
    rw [Sobolev.polynomial_right,Primal.toPrimal_toSobolev]
  rw [← hl,← hr,Sobolev.polynomial_deriv _ 0 hi,Sobolev.polynomial_deriv _ 1 hi,
    u.derivWithin_eq hi (left_mem_Icc.mpr zero_le_one),
    u.derivWithin_eq hi (right_mem_Icc.mpr zero_le_one)]
  exact ⟨rfl,rfl⟩

def Sobolev.admissibleEquiv (n : ℕ) (L : ℝ) :
    {u : Sobolev n // u.matches L} ≃ {v : Primal n // v.matches L} where
  toFun u := ⟨u.val.toPrimal,(u.val.matches_iff L).mp u.property⟩
  invFun v := ⟨v.val.toSobolev,(v.val.toSobolev.matches_iff L).mpr
    (by rw [Primal.toPrimal_toSobolev]; exact v.property)⟩
  left_inv u := Subtype.ext (Sobolev.toSobolev_toPrimal u.val)
  right_inv v := Subtype.ext (Primal.toPrimal_toSobolev v.val)

end TetrationEnergy.Single
