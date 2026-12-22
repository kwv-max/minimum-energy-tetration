import TetrationEnergy.Single.Slit.IterateDomain

/-!
# Local invertibility of the signed iterates

Each allowed iterate is a composition of conformal maps at the
successive orbit points. The backward transport law uses the principal
strip only at the original point, independently of the signed index.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed
open scoped Real ComplexConjugate

variable {L : ℝ} {x : ℂ} {n : ℤ}

private def LocalStep (f : ℂ → ℂ) (x : ℂ) : Prop :=
  AnalyticAt ℂ f x ∧ deriv f x ≠ 0 ∧ f (conj x) = conj (f x)

private theorem step_id (x : ℂ) : LocalStep id x :=
  ⟨analyticAt_id,by rw [deriv_id]; exact one_ne_zero,rfl⟩

private theorem LocalStep.comp {f g : ℂ → ℂ} (hf : LocalStep f (g x)) (hg : LocalStep g x) :
    LocalStep (f ∘ g) x := by
  refine ⟨hf.1.comp hg.1,?_,?_⟩
  · rw [deriv_comp x hf.1.differentiableAt hg.1.differentiableAt]
    exact mul_ne_zero hf.2.1 hg.2.1
  rw [Function.comp_apply,Function.comp_apply,hg.2.2,hf.2.2]

private theorem step_forward (h : Certificate L) (x : ℂ) : LocalStep (forward L) x := by
  have hd : HasDerivAt (forward L) (exp ((L:ℂ)*x) * (L:ℂ)) x := by
    simpa only [forward,mul_one] using! ((hasDerivAt_id' x).const_mul (L:ℂ)).cexp
  refine ⟨by unfold forward; fun_prop,?_,?_⟩
  · rw [hd.deriv]
    exact mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr h.root.Lpos.ne')
  rw [forward,forward,← exp_conj,map_mul,conj_ofReal]

private theorem step_backward (h : Certificate L) (hx : x ∈ slitPlane) :
    LocalStep (backward L) x := by
  have hL := ofReal_ne_zero.mpr h.root.Lpos.ne'
  refine ⟨(analyticAt_clog hx).div analyticAt_const hL,?_,?_⟩
  · exact (((Complex.hasDerivAt_log hx).div_const (L:ℂ)).deriv).trans_ne
      (div_ne_zero (inv_ne_zero (slitPlane_ne_zero hx)) hL)
  rw [backward,backward,log_conj _ (slitPlane_arg_ne_pi hx),map_div₀,conj_ofReal]

private theorem forward_steps (h : Certificate L) (k : ℕ) :
    LocalStep ((forward L)^[k]) x := by
  induction k with
  | zero => exact step_id _
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (step_forward h _).comp ih

private theorem backward_steps (h : Certificate L) (k : ℕ) (had : Allowed (-(k:ℤ)) x) :
    LocalStep ((backward L)^[k]) x := by
  induction k with
  | zero => exact step_id _
  | succ k ih =>
    rw [Function.iterate_succ']
    apply (step_backward h (backward_chain_slit h k had)).comp
    apply ih
    convert had.succ using 1
    omega

private theorem iterate_step (h : Certificate L) (had : Allowed n x) :
    LocalStep (iterate L n) x := by
  obtain ⟨k,rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [int_nonneg]
    exact forward_steps h _
  rw [int_neg]
  exact backward_steps h _ had

theorem iterate_analytic (h : Certificate L) (had : Allowed n x) :
    AnalyticAt ℂ (iterate L n) x :=
  (iterate_step h had).1

theorem iterate_deriv_ne_zero (h : Certificate L) (had : Allowed n x) :
    deriv (iterate L n) x ≠ 0 :=
  (iterate_step h had).2.1

theorem iterate_conj (h : Certificate L) (had : Allowed n x) :
    iterate L n (conj x) = conj (iterate L n x) :=
  (iterate_step h had).2.2

theorem iterate_succ (h : Certificate L) (had : Allowed n x) :
    iterate L (n+1) x = forward L (iterate L n x) := by
  obtain ⟨k,rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [← Nat.cast_succ,int_nonneg,int_nonneg,Function.iterate_succ_apply']
  cases k with
  | zero => rfl
  | succ k =>
    rw [show -((k+1:ℕ):ℤ)+1 = -(k:ℤ) by omega,int_neg,int_neg,Function.iterate_succ_apply']
    exact (forward_backward h (slitPlane_ne_zero (backward_chain_slit h k had))).symm

theorem iterate_transport (h : Certificate L) (hx : |((L:ℂ)*x).im| < π) (n : ℤ) :
    iterate L (n-1) (forward L x) = iterate L n x := by
  obtain ⟨k,rfl | rfl⟩ := n.eq_nat_or_neg
  · cases k with
    | zero => exact backward_forward h hx
    | succ k =>
      rw [show ((k+1:ℕ):ℤ)-1 = (k:ℤ) by omega,int_nonneg,int_nonneg,
        Function.iterate_succ_apply]
  rw [show -(k:ℤ)-1 = -((k+1:ℕ):ℤ) by omega,int_neg,int_neg,
    Function.iterate_succ_apply,backward_forward h hx]

end TetrationEnergy.Single.Slit
