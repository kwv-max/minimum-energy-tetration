import TetrationEnergy.Single.JuliaOneSided

/-! A vector field need only have n continuous derivatives to join
the two solution curves through derivative n+1. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {n : ℕ} {L c : ℝ} {f g t v : ℝ → ℝ}

theorem JetEq.ode_finite (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (hv : ContDiffAt ℝ n v (f 0)) (he : f 0 = g 0)
    (h₁ : JetEq n 0 (_root_.deriv f) (v ∘ f)) (h₂ : JetEq n 0 (_root_.deriv g) (v ∘ g)) :
    JetEq (n+1) 0 f g := by
  have aux (j : ℕ) (hj : j ≤ n+1) : JetEq j 0 f g := by
    induction j with
    | zero =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simpa using he
    | succ j ih =>
      have hm : j ≤ n := Nat.le_of_succ_le_succ hj
      have hm' : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
      have hh := (JetEq.refl j (f 0) v).comp_of_contDiff (ih (by omega))
        (hv.of_le hm') (hv.of_le hm') (hf.of_le hm') (hg.of_le hm')
      exact ((h₁.mono hm).trans (hh.trans (h₂.mono hm).symm)).of_deriv he
  exact aux _ le_rfl

theorem finite_flow_jets (hm : t (-1) = 0) (hz : t 0 = 1)
    (ha : ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (n+1 : ℕ) t x)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n v x)
    (hd : ∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv t y = c * v (t y))
    (hj : JetEq n 0 (fun x => v (Real.exp (L*x))) (fun x => L * Real.exp (L*x) * v x)) :
    JetEq (n+1) 0 t (fun x => Real.exp (L*t (x-1))) := by
  let u (x : ℝ) := t (x-1)
  let f (x : ℝ) := Real.exp (L*x)
  let g := f ∘ u
  have hn : (n : WithTop ℕ∞) ≤ ((n+1:ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  have hu : ContDiffAt ℝ n u 0 :=
    ((ha _ (by norm_num : (0:ℝ)-1 ∈ Icc (-1) 0)).of_le hn).comp 0 (f := fun x : ℝ => x-1)
      (contDiffAt_id.sub contDiffAt_const)
  have h0 : u 0 = 0 := by simp [u,hm]
  have h1 : f (u 0) = 1 := by simp [f,h0]
  have h2 : t 0 = g 0 := hz.trans h1.symm
  have hf : ContDiffAt ℝ n f (u 0) := by unfold f; fun_prop
  have hv₁ : ContDiffAt ℝ n v (f (u 0)) := hv _ (by simp [h1])
  have hv₀ : ContDiffAt ℝ n v (u 0) := hv _ (by simp [h0])
  apply JetEq.ode_finite (v := fun x => c*v x) ((ha _ (by simp)).of_le hn) (hf.comp 0 hu)
    (contDiffAt_const.mul (hv _ (by simp [hz]))) h2
  · exact JetEq.of_eventuallyEq (hd _ (by simp))
  have h₃ : ContDiffAt ℝ n (fun x => L * Real.exp (L*x) * v x) (u 0) :=
    (contDiffAt_const.mul hf).mul hv₀
  have h₄ := hv₁.comp (u 0) hf
  have he := (show JetEq n (u 0) (v ∘ f) (fun x => L * Real.exp (L*x) * v x)
      from h0.symm ▸ hj).comp_of_contDiff (JetEq.refl _ 0 u) h₄ h₃ hu hu
  have he' := (JetEq.refl n 0 (fun _ => c)).mul_of_contDiff he.symm contDiffAt_const
    contDiffAt_const (h₃.comp 0 hu) (h₄.comp 0 hu)
  refine JetEq.trans (JetEq.of_eventuallyEq ?_) he'
  have hsub : Tendsto (fun x : ℝ => x-1) (𝓝 0) (𝓝 (-1)) := by
    simpa using (show ContinuousAt (fun x : ℝ => x-1) 0 by fun_prop).tendsto
  filter_upwards [hsub.eventually (hd _ (by simp)),
    hsub.eventually ((ha (-1) (by simp)).eventually (by simp))] with x hdx hx
  have hu' : HasDerivAt u (c * v (u x)) x := by
    have h := (hx.differentiableAt (by simp)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const 1)
    simpa [hdx,u,Function.comp_def] using h
  have h := (hu'.const_mul L).exp.deriv
  simp only [Pi.mul_apply,Function.comp_apply]
  change deriv (fun x => Real.exp (L * u x)) x = _
  rw [h]
  ring

theorem AdmissibleFunction.julia_of_extension {F : ℝ → ℝ}
    (h : AdmissibleFunction n L F) (hv : ContDiff ℝ n v) (he : EqOn F v (Icc 0 1)) :
    JetEq n 0 (fun x => v (Real.exp (L*x))) (fun x => L * Real.exp (L*x) * v x) := by
  intro j hj
  have hh := h.2.2.2 j hj
  rwa [intervalError_congr n L he,intervalError_iteratedDeriv L hv.contDiffAt hv.contDiffAt hj,
    sub_eq_zero] at hh

end TetrationEnergy.Single
