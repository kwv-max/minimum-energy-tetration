import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Joining real functions at one point

Finite order matching compares ambient derivatives of the two pieces.
The derivative of the joined function again has the matching one-sided
germs, which gives the finite-order statement by induction. Matching
at every order identifies the two analytic germs by their power series.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology

variable {x : ℝ} {f g t : ℝ → ℝ} {k : ℕ}

/-- Ambient jets at a point can be recovered using just the germ within
a set with unique derivatives, provided both functions are smooth there. -/
theorem iteratedDeriv_eq_of_contDiffAt {s : Set ℝ} {j : ℕ}
    (h : t =ᶠ[𝓝[s] x] f) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (ht : ContDiffAt ℝ j t x) (hf : ContDiffAt ℝ j f x) :
    iteratedDeriv j t x = iteratedDeriv j f x := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs ht hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hs hf hx]
  exact h.iteratedDerivWithin_eq (h.eq_of_nhdsWithin hx)

/-- Equality on a set with unique derivatives gives equality of the ambient jets. -/
theorem iteratedDeriv_eqOn_of_contDiffAt {s : Set ℝ} {j : ℕ}
    (h : EqOn t f s) (hs : UniqueDiffOn ℝ s)
    (ht : ∀ y ∈ s, ContDiffAt ℝ j t y) (hf : ∀ y ∈ s, ContDiffAt ℝ j f y) :
    EqOn (iteratedDeriv j t) (iteratedDeriv j f) s := by
  intro y hy
  exact iteratedDeriv_eq_of_contDiffAt h.eventuallyEq_nhdsWithin hs hy (ht y hy) (hf y hy)

private theorem join_sides
    (hl : t =ᶠ[𝓝[≤] x] f) (hr : t =ᶠ[𝓝[≥] x] g) :
    ∀ᶠ y in 𝓝 x, (y < x → t =ᶠ[𝓝 y] f) ∧ (x < y → t =ᶠ[𝓝 y] g) := by
  filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hl),
    eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hr)] with y h₁ h₂
  constructor
  · intro hy
    filter_upwards [h₁,eventually_lt_nhds hy] with z hz hzx using hz hzx.le
  · intro hy
    filter_upwards [h₂,eventually_gt_nhds hy] with z hz hxz using hz hxz.le

/-- The ambient derivative at the join is the common derivative. -/
theorem hasDerivAt_join {d : ℝ} (hf : HasDerivAt f d x) (hg : HasDerivAt g d x)
    (hl : t =ᶠ[𝓝[≤] x] f) (hr : t =ᶠ[𝓝[≥] x] g) :
    HasDerivAt t d x := by
  have ha := hf.hasDerivWithinAt.congr_of_eventuallyEq hl (hl.eq_of_nhdsWithin self_mem_Iic)
  have hb := hg.hasDerivWithinAt.congr_of_eventuallyEq hr (hr.eq_of_nhdsWithin self_mem_Ici)
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using ha.union hb

private theorem contDiffAt_zero_join
    (hf : ContDiffAt ℝ 0 f x) (hg : ContDiffAt ℝ 0 g x)
    (hl : t =ᶠ[𝓝[≤] x] f) (hr : t =ᶠ[𝓝[≥] x] g) : ContDiffAt ℝ 0 t x := by
  have ha := hf.continuousAt.continuousWithinAt.congr_of_eventuallyEq hl
    (hl.eq_of_nhdsWithin self_mem_Iic)
  have hb := hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq hr
    (hr.eq_of_nhdsWithin self_mem_Ici)
  have hc : ContinuousAt t x := by
    simpa only [Iic_union_Ici,continuousWithinAt_univ] using ha.union hb
  suffices ∀ᶠ y in 𝓝 x, ContinuousAt t y by
    exact contDiffAt_zero.mpr ⟨_,this,fun y hy => ContinuousAt.continuousWithinAt hy⟩
  filter_upwards [hf.eventually (by simp),hg.eventually (by simp),join_sides hl hr]
    with y hf' hg' hy
  rcases lt_trichotomy y x with h|rfl|h
  · exact hf'.continuousAt.congr_of_eventuallyEq (hy.1 h)
  · exact hc
  · exact hg'.continuousAt.congr_of_eventuallyEq (hy.2 h)

/-- Matching Taylor coefficients through order `k` joins two `C^k` pieces. -/
theorem contDiffAt_join_of_contDiffAt
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (hl : t =ᶠ[𝓝[≤] x] f) (hr : t =ᶠ[𝓝[≥] x] g)
    (he : ∀ j : ℕ, j ≤ k → iteratedDeriv j f x = iteratedDeriv j g x) :
    ContDiffAt ℝ k t x := by
  induction k generalizing f g t with
  | zero => exact contDiffAt_zero_join hf hg hl hr
  | succ k ih =>
    rw [Nat.cast_succ] at hf hg ⊢
    have h₁ : deriv f x = deriv g x := by simpa using he 1 (Nat.succ_le_succ (Nat.zero_le k))
    have hd : HasDerivAt t (deriv f x) x := by
      refine hasDerivAt_join (hf.differentiableAt (by simp)).hasDerivAt ?_ hl hr
      rw [h₁]
      exact (hg.differentiableAt (by simp)).hasDerivAt
    have hdl : deriv t =ᶠ[𝓝[≤] x] deriv f := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [join_sides hl hr] with y hy hyx
      rcases (show y ≤ x from hyx).eq_or_lt with rfl|h
      · exact hd.deriv
      · exact (hy.1 h).deriv_eq
    have hdr : deriv t =ᶠ[𝓝[≥] x] deriv g := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [join_sides hl hr] with y hy hxy
      rcases (show x ≤ y from hxy).eq_or_lt with rfl|h
      · exact hd.deriv.trans h₁
      · exact (hy.2 h).deriv_eq
    have hc : ContDiffAt ℝ k (deriv t) x := by
      refine ih (f := deriv f) (g := deriv g)
        (hf.fderiv_right_succ.clm_apply (contDiffAt_const (c := (1 : ℝ))))
        (hg.fderiv_right_succ.clm_apply (contDiffAt_const (c := (1 : ℝ)))) hdl hdr ?_
      intro j hj
      simpa only [iteratedDeriv_succ'] using he (j+1) (Nat.succ_le_succ hj)
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun y => ContinuousLinearMap.toSpanSingleton ℝ (deriv t y),
        eventually_iff_exists_mem.mp ?_,
        (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hc⟩
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp),join_sides hl hr]
      with y hf' hg' hy
    suffices DifferentiableAt ℝ t y from this.hasDerivAt.hasFDerivAt
    rcases lt_trichotomy y x with h|rfl|h
    · exact (hf'.differentiableAt (by simp)).congr_of_eventuallyEq (hy.1 h)
    · exact hd.differentiableAt
    · exact (hg'.differentiableAt (by simp)).congr_of_eventuallyEq (hy.2 h)

/-- Finite-order matching for analytic pieces. -/
theorem contDiffAt_join (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hl : t =ᶠ[𝓝[≤] x] f) (hr : t =ᶠ[𝓝[≥] x] g)
    (he : ∀ j : ℕ, j ≤ k → iteratedDeriv j f x = iteratedDeriv j g x) :
    ContDiffAt ℝ k t x :=
  contDiffAt_join_of_contDiffAt hf.contDiffAt hg.contDiffAt hl hr he

/-- The Taylor series determines the real analytic germ. -/
theorem analytic_germs_eq_of_iteratedDeriv_eq
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (he : ∀ j : ℕ, iteratedDeriv j f x = iteratedDeriv j g x) :
    f =ᶠ[𝓝 x] g := by
  have h := hf.hasFPowerSeriesAt
  simp_rw [he] at h
  filter_upwards [h.eventually_hasSum_sub,hg.hasFPowerSeriesAt.eventually_hasSum_sub]
    with y hy hy' using hy.unique hy'

/-- Matching all coefficients through a join preserves real analyticity. -/
theorem analyticAt_join (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hl : t =ᶠ[𝓝[≤] x] f) (hr : t =ᶠ[𝓝[≥] x] g)
    (he : ∀ j : ℕ, iteratedDeriv j f x = iteratedDeriv j g x) :
    AnalyticAt ℝ t x := by
  apply hf.congr
  filter_upwards [eventually_nhdsWithin_iff.mp hl,eventually_nhdsWithin_iff.mp hr,
    analytic_germs_eq_of_iteratedDeriv_eq hf hg he] with y hy hy' hy''
  rcases le_total y x with h|h
  · exact (hy h).symm
  · exact hy''.trans (hy' h).symm

end TetrationEnergy.Single
