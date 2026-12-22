import TetrationEnergy.Single.Sobolev.OriginalEnergy
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Order.Interval.Set.Infinite

/-! The original single-order problem on continuous Sobolev representatives.
The order is k = n+1. A polynomial gives a canonical extension to ℝ, and
uniqueness for arbitrary competitors is pointwise on the closed interval. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {n : ℕ} {L : ℝ} {f : ℝ → ℝ}

theorem AdmissibleFunction.endpoints (h : AdmissibleFunction n L f) :
    f 0 = 1 ∧ f 1 = L := by
  refine ⟨h.2.2.1,?_⟩
  have he := h.2.2.2 0 (Nat.zero_le _)
  simpa [intervalError,intervalTaylor,h.2.2.1,sub_eq_zero] using he

/-- A polynomial chosen solely from the interval data. -/
def minimumPolynomial (n : ℕ) (L : ℝ) : Polynomial ℝ :=
  (minimizer_degree n L).choose

def minimumSequence (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (minimumPolynomial n L).eval x

theorem minimumPolynomial_degree (n : ℕ) (L : ℝ) :
    (minimumPolynomial n L).natDegree ≤ 2*(n+1)-1 := by
  rw [show 2*(n+1)-1 = 2*n+1 by omega]
  exact (minimizer_degree n L).choose_spec.1

theorem minimumSequence_eq (n : ℕ) (L : ℝ) :
    EqOn (minimumSequence L n) (minimizer n L).value (Icc 0 1) :=
  fun x hx => ((minimizer_degree n L).choose_spec.2 x hx).symm

theorem minimizingFunction_iff_minimumSequence (hL : 0 < L) :
    MinimizingFunction n L f ↔ EqOn f (minimumSequence L n) (Icc 0 1) := by
  rw [minimizingFunction_iff hL]
  exact ⟨fun h => h.trans (minimumSequence_eq n L).symm,
    fun h => h.trans (minimumSequence_eq n L)⟩

theorem minimumSequence_minimizes (hL : 0 < L) :
    ∀ n, MinimizingFunction n L (minimumSequence L n) :=
  fun _ => (minimizingFunction_iff_minimumSequence hL).mpr (fun _ _ => rfl)

/-- One sequence works for every order. Every continuous minimizer, including
every choice of extension away from [0,1], agrees with it on the interval. -/
theorem original_minimum_sequence (hL : 0 < L) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, MinimizingFunction n L (F n)) ∧
      (∀ n f, MinimizingFunction n L f → EqOn f (F n) (Icc 0 1)) ∧
      (∀ n, ∃ p : Polynomial ℝ, p.natDegree ≤ 2*(n+1)-1 ∧ F n = fun x => p.eval x) :=
  ⟨minimumSequence L,minimumSequence_minimizes hL,
    fun _ _ h => (minimizingFunction_iff_minimumSequence hL).mp h,
    fun n => ⟨minimumPolynomial n L,minimumPolynomial_degree n L,rfl⟩⟩

/-- The positive-order formulation, with a unique polynomial witness. -/
theorem original_minimum (k : ℕ) (hk : 0 < k) (hL : 0 < L) :
    ∃! p : Polynomial ℝ, p.natDegree ≤ 2*k-1 ∧
      MinimizingFunction (k-1) L (fun x => p.eval x) ∧
      ∀ f, MinimizingFunction (k-1) L f ↔ EqOn f (fun x => p.eval x) (Icc 0 1) := by
  refine ⟨minimumPolynomial (k-1) L,⟨?_,minimumSequence_minimizes hL _,
    fun _ => minimizingFunction_iff_minimumSequence hL⟩,?_⟩
  · simpa only [Nat.sub_add_cancel hk] using minimumPolynomial_degree (k-1) L
  · intro q hq
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.Icc_infinite (zero_lt_one : (0:ℝ) < 1)).mono
      (fun _ hx => (minimizingFunction_iff_minimumSequence hL).mp hq.2.1 hx)

theorem MinimizingFunction.polynomial (h : MinimizingFunction n L f) (hL : 0 < L) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2*(n+1)-1 ∧ EqOn f (fun x => p.eval x) (Icc 0 1) :=
  ⟨minimumPolynomial n L,minimumPolynomial_degree n L,
    (minimizingFunction_iff_minimumSequence hL).mp h⟩

/-- The first member of the sequence is the affine interpolant, including
the constant case L = 1. -/
theorem minimumSequence_order_one (hL : 0 < L) :
    minimumSequence L 0 = fun x => 1 + (L-1)*x := by
  obtain ⟨h₀,h₁⟩ := (minimumSequence_minimizes hL 0).1.endpoints
  obtain ⟨a,b,he⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (show (minimumPolynomial 0 L).natDegree ≤ 1 from minimumPolynomial_degree 0 L)
  funext x
  simp only [minimumSequence,he,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C,mul_zero,zero_add,mul_one] at h₀ h₁ ⊢
  rw [h₀,show a = L-1 by linarith]
  ring

theorem minimizingFunction_order_one (hL : 0 < L) :
    MinimizingFunction 0 L f ↔ EqOn f (fun x => 1 + (L-1)*x) (Icc 0 1) := by
  rw [minimizingFunction_iff_minimumSequence hL,minimumSequence_order_one hL]

theorem minimum_energy_order_one (hL : 0 < L) (h : MinimizingFunction 0 L f) :
    derivativeEnergy 0 f = (L-1)^2 := by
  rw [derivativeEnergy_congr 0 ((minimizingFunction_order_one hL).mp h)]
  simp [derivativeEnergy,iteratedDeriv_one,deriv_const_add',deriv_const_mul_id']

/-- Passing between normalized Sobolev classes and their continuous
representatives preserves the minimization statement in both directions. -/
theorem Sobolev.isMinimum_iff_minimizingFunction (u : Sobolev n) (hL : 0 < L) :
    u.IsMinimum L ↔ MinimizingFunction n L u.value := by
  rw [Sobolev.isMinimum_iff,minimizingFunction_iff hL]
  constructor
  · intro h
    refine u.value_eq.trans ?_
    rw [(primal_unique n hL).unique h (is_minimizer n hL)]
    exact fun _ _ => rfl
  · intro h
    have he : u.toPrimal = minimizer n L := by
      apply Primal.eq_of_value_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (u.value_eq.symm.trans h) hx
    rw [he]
    exact is_minimizer n hL

theorem Sobolev.minimum_polynomial (n : ℕ) (hL : 0 < L) :
    ∃! u : Sobolev n, u.IsMinimum L ∧
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2*(n+1)-1 ∧ EqOn u.value (fun x => p.eval x) (Icc 0 1) := by
  obtain ⟨v,hv,hu⟩ := Sobolev.minimum_unique n hL
  exact ⟨v,⟨hv,((v.isMinimum_iff_minimizingFunction hL).mp hv).polynomial hL⟩,
    fun u h => hu u h.1⟩

end TetrationEnergy.Single

