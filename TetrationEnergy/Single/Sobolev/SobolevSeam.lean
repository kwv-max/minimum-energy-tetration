import TetrationEnergy.Single.Sobolev.SobolevTaylor

/-! The endpoint equation stated with one-sided derivatives of the weak
function. For order at least two we identify it also with Jets.Admissible.
At order one there is just the condition on the values. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace
variable {n i : ℕ} {L : ℝ}

def intervalError (n : ℕ) (f : ℝ → ℝ) (L x : ℝ) :=
  intervalTaylor n f 1 (Real.exp (L*x)) - L * Real.exp (L*x) * intervalTaylor n f 0 x

def Sobolev.matches (u : Sobolev n) (L : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ n → iteratedDeriv i (intervalError n u.value L) 0 = 0

theorem Primal.error_eq (u : Primal n) (L : ℝ) :
    intervalError n u.value L = u.error L := by
  funext x
  rw [intervalError,u.right_taylor,u.left_taylor,Primal.error]

namespace Sobolev

theorem error_eq (u : Sobolev n) (L : ℝ) :
    intervalError n u.value L = u.toPrimal.error L := by
  funext x
  rw [intervalError, ← u.polynomial_eq (right_mem_Icc.mpr zero_le_one),
    ← u.polynomial_eq (left_mem_Icc.mpr zero_le_one), u.polynomial_right,
    u.polynomial_left, Primal.error]

theorem matches_iff (u : Sobolev n) (L : ℝ) :
    u.matches L ↔ u.toPrimal.matches L := by
  rw [Sobolev.matches,u.error_eq,Primal.matches]

theorem value_one (u : Sobolev n) :
    u.value 1 = 1 + pairing (n+1) 0 oneH u.rows := by
  have h := u.jet_eq (Nat.zero_le n) (right_mem_Icc.mpr zero_le_one)
  rw [jet_zero,value_zero,anti] at h
  have he : pairing (n+1) 0 oneH u.rows = ∫ x in (0:ℝ)..1, u.row 0 x := by
    change ⟪oneH, u.row 0⟫ = _
    rw [oneH,inner_integral (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp
      (Filter.EventuallyEq.rfl : ⇑(u.row 0) =ᵐ[μ] ⇑(u.row 0))]
    simp
  rw [he,h]

theorem error_at_zero (u : Sobolev n) (L : ℝ) :
    u.toPrimal.error L 0 = u.value 1 - L := by
  rw [Primal.error, ← u.polynomial_left, ← u.polynomial_right]
  simp [polynomial]

theorem endpoint (u : Sobolev n) (hm : u.matches L) : u.value 1 = L := by
  have h := (u.matches_iff L).mp hm 0 (Nat.zero_le _)
  rwa [iteratedDeriv_zero,error_at_zero,sub_eq_zero] at h

private lemma expansion (u : Sobolev n) (t : ℝ) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) (hi : 0 < i) (hin : i ≤ n) :
    iteratedDeriv i (fun x => u.polynomial t (f x + t)) 0 =
      ∑ j ∈ Finset.range i, u.jet (j+1) t / ((j+1).factorial : ℝ) *
        iteratedDeriv i (fun x => f x ^ (j+1)) 0 := by
  have hc := hf.contDiffAt (n := (i : WithTop ℕ∞))
  simp only [polynomial,add_sub_cancel_right]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),iteratedDeriv_const,if_neg hi.ne',
    zero_add,iteratedDeriv_fun_sum (fun _ _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul _ (hc.pow _)]
  symm
  apply Finset.sum_subset (Finset.range_mono hin)
  intro j _ hj
  simp only [Finset.mem_range] at hj
  have ha : 1 ≤ analyticOrderAt f 0 := Order.one_le_iff_ne_zero.mpr
    (hf.analyticOrderAt_ne_zero.mpr hf0)
  have hb : ↑(j+1) ≤ analyticOrderAt (f ^ (j+1)) 0 := by
    rw [analyticOrderAt_pow hf,nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) ha
  have hv := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.pow (j+1))).mp hb i
    (by omega)
  change iteratedDeriv i (fun x => f x ^ (j+1)) 0 = 0 at hv
  rw [hv,mul_zero]

theorem polynomial_deriv (u : Sobolev n) (t : ℝ) (hi : i ≤ n) :
    iteratedDeriv i (u.polynomial t) t = u.jet i t := by
  cases i with
  | zero => simp [polynomial]
  | succ i =>
    have he := u.expansion t (f := fun x => x) (by fun_prop) rfl (by omega) hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))] at he
    · rw [iteratedDeriv_pow,Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one,
        div_mul_cancel₀ _ (by positivity)] at he
      simpa only [iteratedDeriv_comp_add_const,zero_add] using he
    · intro j hj hne
      have := Finset.mem_range.mp hj
      rw [iteratedDeriv_pow,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

theorem error_deriv (u : Sobolev n) (L : ℝ) (hi : 0 < i) (hin : i ≤ n) :
    iteratedDeriv i (u.toPrimal.error L) 0 = jetRow (n+1) i L u.rows - L^(i+1) := by
  have h₁ : ContDiffAt ℝ (i : WithTop ℕ∞)
      (fun x => u.polynomial 1 (Real.exp (L*x))) 0 := by unfold polynomial; fun_prop
  have h₂ : ContDiffAt ℝ (i : WithTop ℕ∞) (u.polynomial 0) 0 := by
    unfold polynomial; fun_prop
  have hf : u.toPrimal.error L = fun x => u.polynomial 1 (Real.exp (L*x)) -
      u.polynomial 0 x * (L*Real.exp (L*x)) := by
    funext x
    rw [Primal.error,u.polynomial_left,u.polynomial_right,mul_comm (L*_)]
  have he := u.expansion 1 (f := fun x => Real.exp (L*x)-1) (by fun_prop)
    (by simp) hi hin
  simp only [sub_add_cancel] at he
  rw [hf,iteratedDeriv_fun_sub h₁ (h₂.mul (by fun_prop)),he,
    iteratedDeriv_fun_mul h₂ (by fun_prop),Finset.sum_range_succ']
  have hd (j : ℕ) : iteratedDeriv j (fun x : ℝ => L*Real.exp (L*x)) 0 = L^(j+1) := by
    rw [iteratedDeriv_const_mul _ (by fun_prop),iteratedDeriv_exp_const_mul]
    simp [pow_succ,mul_comm]
  have h0 : u.polynomial 0 0 = 1 := by simp [polynomial]
  simp only [hd,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,iteratedDeriv_zero,h0]
  rw [← sub_sub, ← Finset.sum_sub_distrib, jetRow,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [u.polynomial_deriv 0 (show j+1 ≤ n by omega),show i-(j+1)+1 = i-j by omega]
  simp only [sub_apply,smul_apply,smul_eq_mul,jet,jetValue]
  ring

theorem row_one (u : Sobolev n) (L : ℝ) :
    jetRow (n+1) 1 L u.rows = L * pairing (n+1) 1 oneH u.rows := by
  have he : deriv (fun x : ℝ => Real.exp (L*x)-1) 0 = L := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul L).exp.sub_const 1).deriv
  simp only [jetRow, Finset.sum_range_one, sub_apply, smul_apply,smul_eq_mul,
    Nat.zero_add,pow_one,iteratedDeriv_one, he,Nat.factorial_one,Nat.cast_one,div_one,
    Nat.choose_self,one_mul,Nat.sub_zero]
  rw [← mul_sub,trace_diff]

theorem matches_iff_admissible (u : Sobolev n) (hL : 0 < L) (hn : 0 < n) :
    u.matches L ↔ u.rows ∈ Admissible (n+1) L := by
  constructor
  · intro hm
    have h := (u.matches_iff L).mp hm
    refine ⟨u.weak,?_,?_,?_⟩
    · have hv := u.endpoint hm
      rw [value_one] at hv
      linarith
    · have h1 := h 1 hn
      rw [error_deriv u L (by decide) hn,row_one,sub_eq_zero,show 1+1 = 2 by rfl,pow_two] at h1
      exact mul_left_cancel₀ hL.ne' h1
    · intro j hj hjn
      have hv := h j (by omega)
      rw [error_deriv u L (by omega) (by omega),sub_eq_zero] at hv
      exact hv
  · intro ha
    apply (u.matches_iff L).mpr
    intro j hj
    by_cases hz : j = 0
    · subst j
      rw [iteratedDeriv_zero,error_at_zero,value_one,ha.2.1]
      ring
    rw [error_deriv u L (by omega) hj,sub_eq_zero]
    by_cases h1 : j = 1
    · subst j
      rw [row_one,ha.2.2.1,show 1+1 = 2 by rfl,pow_two]
    exact ha.2.2.2 j (by omega) (by omega)

theorem matches_order_one (u : Sobolev 0) (L : ℝ) :
    u.matches L ↔ u.value 1 = L := by
  refine ⟨u.endpoint,fun h => (u.matches_iff L).mpr ?_⟩
  intro j hj
  rw [show j = 0 by omega,iteratedDeriv_zero,error_at_zero,h,sub_self]

end Sobolev
end TetrationEnergy.Single
