import TetrationEnergy.Single.JuliaOneSided
import TetrationEnergy.Single.Original

/-!
# The literal positive-order problem

A continuous representative is used on [0,1]. Both sides of the Julia
matching law use only values from this interval. The functional is the
integral of the square of the kth derivative, with no lower-order terms.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology

def Trial (L : ℝ) (k : ℕ) (g : ℝ → ℝ) : Prop :=
  InSobolev k g ∧ ContinuousOn g (Icc 0 1) ∧ g 0 = 1 ∧ ∀ j < k,
    iteratedDerivWithin j (fun x => g (Real.exp (L*x))) (Iic 0) 0 =
      iteratedDerivWithin j (fun x => L * Real.exp (L*x) * g x) (Ici 0) 0

def energyAt (k : ℕ) (g : ℝ → ℝ) := ∫ x in (0:ℝ)..1, (iteratedDeriv k g x)^2

def Least (L : ℝ) (k : ℕ) (g : ℝ → ℝ) : Prop :=
  Trial L k g ∧ ∀ f, Trial L k f → energyAt k g ≤ energyAt k f

variable {L : ℝ} {g : ℝ → ℝ} {k : ℕ}

theorem trial_iff (hL : 0 < L) (hk : 0 < k) :
    Trial L k g ↔ AdmissibleFunction (k-1) L g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · rintro ⟨hw,hc,h₀,h⟩
    exact (admissibleFunction_iff_julia_one_sided hL hw hc).mpr
      ⟨h₀,fun j hj => h j (Nat.lt_succ_of_le hj)⟩
  intro h
  exact ⟨h.1,h.2.1,h.2.2.1,fun j hj => h.julia_one_sided hL j (Nat.le_of_lt_succ hj)⟩

theorem energyAt_eq (hk : 0 < k) (f : ℝ → ℝ) :
    energyAt k f = derivativeEnergy (k-1) f := by
  rw [derivativeEnergy,Nat.sub_add_cancel hk,energyAt]

theorem least_iff (hL : 0 < L) (hk : 0 < k) :
    Least L k g ↔ MinimizingFunction (k-1) L g := by
  simp only [Least,MinimizingFunction,trial_iff hL hk,energyAt_eq hk]

theorem least_polynomial (hL : 0 < L) (hk : 0 < k) :
    ∃! p : Polynomial ℝ, p.natDegree ≤ 2*k-1 ∧ Least L k (fun x => p.eval x) ∧
      ∀ f, Least L k f ↔ EqOn f (fun x => p.eval x) (Icc 0 1) := by
  simp only [least_iff hL hk]
  exact original_minimum k hk hL

def minimumAt (L : ℝ) (k : ℕ) := minimumSequence L (k-1)

theorem minimumAt_spec (hL : 0 < L) {k : ℕ} (hk : 0 < k) :
    MinimizingFunction (k-1) L (minimumAt L k) ∧
    (∀ g, MinimizingFunction (k-1) L g ↔ EqOn g (minimumAt L k) (Icc 0 1)) ∧
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2*k-1 ∧ minimumAt L k = fun x => p.eval x := by
  refine ⟨minimumSequence_minimizes hL _,fun _ => minimizingFunction_iff_minimumSequence hL,
    minimumPolynomial (k-1) L,?_,rfl⟩
  simpa only [Nat.sub_add_cancel hk] using minimumPolynomial_degree (k-1) L

theorem minimumAt_least (hL : 0 < L) (hk : 0 < k) :
    Least L k (minimumAt L k) :=
  (least_iff hL hk).mpr (minimumAt_spec hL hk).1

theorem least_iff_eqOn (hL : 0 < L) (hk : 0 < k) :
    Least L k g ↔ EqOn g (minimumAt L k) (Icc 0 1) :=
  (least_iff hL hk).trans ((minimumAt_spec hL hk).2.1 g)

/-- The objective is independent of the representative of each weak derivative. -/
theorem energyAt_eq_weak (hk : 0 < k) (hc : ContinuousOn g (Icc 0 1))
    (D : ℕ → ℝ → ℝ) (h₀ : D 0 = g)
    (hm : ∀ j ≤ k, MeasureTheory.MemLp (D j) 2 Jets.μ)
    (hd : ∀ j < k, WeakDerivative (D j) (D (j+1))) :
    energyAt k g = ∫ x in (0:ℝ)..1, (D k x)^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact derivativeEnergy_eq_weak hc D h₀ hm hd

theorem Sobolev.isMinimum_iff_least {n : ℕ} (u : Sobolev n) (hL : 0 < L) :
    u.IsMinimum L ↔ Least L (n+1) u.value :=
  (u.isMinimum_iff_minimizingFunction hL).trans (least_iff hL (Nat.succ_pos n)).symm

theorem Trial.endpoints (h : Trial L k g) (hL : 0 < L) (hk : 0 < k) :
    g 0 = 1 ∧ g 1 = L :=
  ((trial_iff hL hk).mp h).endpoints

theorem energyAt_nonneg (k : ℕ) (g : ℝ → ℝ) : 0 ≤ energyAt k g :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

/-- The meaningful range for a factor relative to a positive minimum is M ≥ 1.
If the minimum vanishes, the comparison is equivalent to exact minimality. -/
theorem exists_trial_factor (hL : 0 < L) (hk : 0 < k) (M : ℝ) :
    (∃ g, Trial L k g ∧ energyAt k g ≤ M * energyAt k (minimumAt L k)) ↔
      1 ≤ M ∨ energyAt k (minimumAt L k) = 0 := by
  have h := minimumAt_least hL hk
  constructor
  · rintro ⟨f,hf,he⟩
    rcases (energyAt_nonneg k (minimumAt L k)).eq_or_lt with heq | hp
    · exact Or.inr heq.symm
    · exact Or.inl (le_of_mul_le_mul_right (by rw [one_mul]; exact (h.2 _ hf).trans he) hp)
  intro hm
  refine ⟨_,h.1,?_⟩
  rcases hm with hm | hm
  · exact le_mul_of_one_le_left (energyAt_nonneg k _) hm
  · rw [hm,mul_zero]

theorem Trial.least_of_zero_bound (h : Trial L k g) (he : energyAt k g ≤ 0) :
    Least L k g := ⟨h,fun f _ => he.trans (energyAt_nonneg k f)⟩

theorem minimumAt_one (hL : 0 < L) :
    minimumAt L 1 = fun x => 1 + (L-1)*x := by
  obtain ⟨p,hp,he⟩ := (minimumAt_spec hL one_pos).2.2
  have h := (minimumAt_least hL one_pos).1.endpoints hL one_pos
  obtain ⟨a,b,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (show p.natDegree ≤ 1 from hp)
  rw [he] at h ⊢
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    mul_zero,zero_add,mul_one] at h ⊢
  funext x
  have h₁ := h.1
  have h₂ : a = L-1 := by linarith [h.2]
  rw [h₁,h₂,add_comm]

theorem minimumAt_energy_one (hL : 0 < L) :
    energyAt 1 (minimumAt L 1) = (L-1)^2 := by
  rw [energyAt,minimumAt_one hL,iteratedDeriv_one]
  have hd : deriv (fun x : ℝ => 1 + (L-1)*x) = fun _ => L-1 := by
    funext x
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (L-1)).const_add 1).deriv
  simp [hd]

end TetrationEnergy.Single
