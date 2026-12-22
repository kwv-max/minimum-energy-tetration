import TetrationEnergy.JetTransfer
import Mathlib.Analysis.Analytic.Order

/-! 실수 접합 행에서 양 끝 다항식의 복소 k중 영점으로. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set Filter Topology Sector MeasureTheory ContinuousLinearMap

open scoped ContDiff
variable {k n : ℕ} {L : ℝ} {u : Space k}

private lemma kernel_diff : K 1 - K 0 = oneH := by
  apply Lp.ext
  have hx : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 := by
    unfold μ
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [Lp.coeFn_sub (K 1) (K 0), (kernel_mem 1).coeFn_toLp,
    (kernel_mem 0).coeFn_toLp,(memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp,hx]
    with x hd h1 h0 ho h
  rw [hd,Pi.sub_apply]
  unfold K oneH
  rw [h1,h0,ho]
  simp [kernel,not_lt.mpr h.2,h.1]

theorem trace_diff (u : Space k) (i : ℕ) :
    traceAt k i 1 u - traceAt k i 0 u = pairing k (i+1) oneH u := by
  simp only [traceAt,add_apply,add_sub_add_left_eq_sub]
  rw [← kernel_diff]
  exact (inner_sub_left (𝕜 := ℝ) (K 1) (K 0) (entry k (i+1) u)).symm

theorem primitive_one (hu : u ∈ Admissible k L) : primitive u 1 = L := by
  unfold primitive
  have h : pairing k 0 (K 1) u - pairing k 0 (K 0) u = pairing k 0 oneH u := by
    rw [← kernel_diff]
    exact (inner_sub_left (𝕜 := ℝ) (K 1) (K 0) (entry k 0 u)).symm
  rw [h,hu.2.1]
  ring

private def coefR (u : Space k) (t : ℝ) (i : ℕ) :=
  traceAt k i t u / ((i+1).factorial : ℝ)

private def expansion (u : Space k) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  primitive u t + ∑ i ∈ Finset.range (k-1), coefR u t i * (f x)^(i+1)

private lemma expand_jet (u : Space k) (t : ℝ) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) (hn : 0 < n) (hnk : n < k) :
    iteratedDeriv n (expansion u t f) 0 =
      ∑ i ∈ Finset.range n, coefR u t i * iteratedDeriv n (fun x => f x ^ (i+1)) 0 := by
  have hc := hf.contDiffAt (n := (n : WithTop ℕ∞))
  unfold expansion
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),iteratedDeriv_const,if_neg hn.ne',
    zero_add, iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul _ (hc.pow _)]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : n ≤ k-1))
  intro i _ hi
  simp only [Finset.mem_range] at hi
  have ha : 1 ≤ analyticOrderAt f 0 := Order.one_le_iff_ne_zero.mpr
    (hf.analyticOrderAt_ne_zero.mpr hf0)
  have hb : ↑(i+1) ≤ analyticOrderAt (f ^ (i+1)) 0 := by
    rw [analyticOrderAt_pow hf,nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) ha
  have hv := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.pow (i+1))).mp hb n
    (by omega)
  change iteratedDeriv n (fun x => f x ^ (i+1)) 0 = 0 at hv
  rw [hv,mul_zero]

private lemma left_deriv (u : Space k) (hnk : n+1 < k) :
    iteratedDeriv (n+1) (expansion u 0 (fun x => x)) 0 = traceAt k n 0 u := by
  rw [expand_jet u 0 (by fun_prop) rfl (by omega) hnk,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · rw [iteratedDeriv_pow,Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one,coefR]
    exact div_mul_cancel₀ _ (by positivity)
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [iteratedDeriv_pow,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

private lemma rows (hu : u ∈ Admissible k L) (hn : 0 < n) (hnk : n < k) :
    jetRow k n L u = L^(n+1) := by
  by_cases h : 2 ≤ n
  · exact hu.2.2.2 n h hnk
  have hn1 : n = 1 := by omega
  subst n
  have he : deriv (fun x : ℝ => Real.exp (L*x)-1) 0 = L := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul L).exp.sub_const 1).deriv
  have ht := trace_diff u 0
  rw [hu.2.2.1] at ht
  simp only [jetRow, Finset.sum_range_one, sub_apply, smul_apply,smul_eq_mul,
    Nat.zero_add,pow_one,iteratedDeriv_one, he,Nat.factorial_one,Nat.cast_one,div_one,
    Nat.choose_self,one_mul,Nat.sub_zero]
  linear_combination L * ht


private def realError (u : Space k) (L x : ℝ) :=
  expansion u 1 (fun t => Real.exp (L*t)-1) x -
    expansion u 0 (fun t => t) x * (L*Real.exp (L*x))

private lemma real_flat (hu : u ∈ Admissible k L) (hnk : n < k) :
    iteratedDeriv n (realError u L) 0 = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [realError, expansion,primitive_one hu,show primitive u 0 = 1 by simp [primitive]]
  have hp := Nat.pos_of_ne_zero hn
  have h₁ : ContDiffAt ℝ (n : WithTop ℕ∞)
      (expansion u 1 (fun t => Real.exp (L*t)-1)) 0 := by unfold expansion; fun_prop
  have h₂ : ContDiffAt ℝ (n : WithTop ℕ∞) (expansion u 0 (fun t => t)) 0 := by
    unfold expansion; fun_prop
  unfold realError
  rw [iteratedDeriv_fun_sub h₁ (h₂.mul (by fun_prop)),expand_jet u 1 (by fun_prop)
    (by simp) hp hnk,iteratedDeriv_fun_mul h₂ (by fun_prop),Finset.sum_range_succ']
  have hd (i : ℕ) : iteratedDeriv i (fun x : ℝ => L*Real.exp (L*x)) 0 = L^(i+1) := by
    rw [iteratedDeriv_const_mul _ (by fun_prop),iteratedDeriv_exp_const_mul]
    simp [pow_succ,mul_comm]
  have h0 : expansion u 0 (fun t => t) 0 = 1 := by simp [expansion,primitive]
  simp only [hd,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,iteratedDeriv_zero,h0]
  rw [← sub_sub,sub_eq_zero, ← Finset.sum_sub_distrib, ← rows hu hp hnk,jetRow,sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [left_deriv u (by omega : i+1 < k),show n-(i+1)+1 = n-i by omega]
  simp only [sub_apply,smul_apply,smul_eq_mul,coefR]
  ring

def endpointError (u : Space k) (L : ℝ) (z : ℂ) :=
  poly k 1 (taylor u 1) (expMap L z) - (L:ℂ) * expMap L z * poly k 0 (taylor u 0) z

theorem endpoint_diff (u : Space k) (L : ℝ) : Differentiable ℂ (endpointError u L) := by
  unfold endpointError poly expMap
  fun_prop

lemma restrict_jet {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℂ ∞ F)
    (he : ∀ x : ℝ, F x = ↑(f x)) (j : ℕ) (x : ℝ) :
    iteratedDeriv j F (x:ℂ) = ↑(iteratedDeriv j f x) := by
  induction j generalizing x with
  | zero => simpa using he x
  | succ j ih =>
    have hj : (j : WithTop ℕ∞) < ∞ := by exact_mod_cast (ENat.coe_lt_top j)
    have h := (hF.differentiable_iteratedDeriv j hj (x:ℂ)).hasDerivAt.comp_ofReal
    simp only [ih] at h
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact h.unique (hf.differentiable_iteratedDeriv j hj x).hasDerivAt.ofReal_comp


private lemma real_poly (u : Space k) (hk : 0 < k) (t x : ℝ) :
    poly k (t:ℂ) (taylor u t) x = ↑(expansion u t (fun y => y-t) x) := by
  unfold poly expansion
  rw [show Finset.range k = Finset.range ((k-1)+1) by rw [Nat.sub_add_cancel hk],
    Finset.sum_range_succ',add_comm]
  simp only [taylor,pow_zero,mul_one,coefR,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub]

theorem endpoint_flat (hu : u ∈ Admissible k L) (hn : n < k) :
    iteratedDeriv n (endpointError u L) 0 = 0 := by
  have hk : 0 < k := by omega
  have he (x : ℝ) : endpointError u L x = ↑(realError u L x) := by
    unfold endpointError expMap realError
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_zero,
      real_poly u hk,real_poly u hk]
    simp only [sub_zero,Complex.ofReal_sub,Complex.ofReal_mul]
    rw [mul_comm ((L:ℂ) * ↑(Real.exp (L*x)))]
    rfl
  have hr : ContDiff ℝ ∞ (realError u L) := by unfold realError expansion; fun_prop
  have hc : ContDiff ℂ ∞ (endpointError u L) := by unfold endpointError poly expMap; fun_prop
  simpa only [Complex.ofReal_zero,real_flat hu hn] using restrict_jet hr hc he n 0

end TetrationEnergy.Jets
