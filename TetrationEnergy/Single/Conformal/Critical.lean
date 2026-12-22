import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Critical points and local fibers of a holomorphic function.

Factor the first nonzero term and take an analytic root of the remaining
factor after normalizing it to 1. A nontrivial root of unity then produces
another point of each nearby noncentral fiber in any given neighborhood.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Filter Topology Complex
open scoped Real

variable {F : ℂ → ℂ} {z : ℂ}

/-- Normal form for a nonconstant analytic germ, with derivative one
for the local coordinate. -/
theorem local_power_coordinate (hf : AnalyticAt ℂ F z)
    (hn : ¬ ∀ᶠ w in 𝓝 z, F w = F z) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℂ, c ≠ 0 ∧ ∃ A : ℂ → ℂ,
      A z = 0 ∧ HasStrictDerivAt A 1 z ∧
      ∀ᶠ w in 𝓝 z, F w - F z = (A w)^n * c := by
  have ha : AnalyticAt ℂ (fun w => F w - F z) z := hf.sub analyticAt_const
  obtain ⟨n,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using hn)
  simp only [smul_eq_mul] at he
  have hp : 0 < n := by
    by_contra! h
    have h₀ := he.self_of_nhds
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul,sub_self] at h₀
    exact hg₀ h₀.symm
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let u := fun w => exp (log (g w / g z) / (n:ℂ))
  have hu : AnalyticAt ℂ u z := by
    have hh : AnalyticAt ℂ (fun w => g w / g z) z := hg.div analyticAt_const hg₀
    have h₁ : g z / g z ∈ slitPlane := by rw [div_self hg₀]; exact one_mem_slitPlane
    exact ((hh.clog h₁).div analyticAt_const hn').cexp'
  have hu₀ : u z = 1 := by simp [u,div_self hg₀]
  refine ⟨n,hp,g z,hg₀,fun w => (w-z)*u w,by simp,?_,?_⟩
  · have hA : AnalyticAt ℂ (fun w => (w-z)*u w) z :=
      (analyticAt_id.sub analyticAt_const).mul hu
    have hd : HasDerivAt (fun w => (w-z)*u w) 1 z := by
      exact (((hasDerivAt_id' z).sub_const z).fun_mul hu.differentiableAt.hasDerivAt).congr_deriv
        (by simp [hu₀])
    rw [← hd.deriv]
    exact hA.hasStrictDerivAt
  · filter_upwards [he,hg.continuousAt.eventually_ne hg₀] with w hw hm
    rw [hw,mul_pow,mul_assoc]
    unfold u
    rw [← exp_nat_mul,mul_div_cancel₀ _ hn',exp_log (div_ne_zero hm hg₀),div_mul_cancel₀ _ hg₀]

/-- It is enough that locally singleton fibers occur frequently at the
point. The neighborhood in the fiber condition is fixed, while the
points with singleton fibers may approach from any directions. -/
theorem deriv_ne_of_frequent_fiber {F : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ F z)
    (hu : ∃ U ∈ 𝓝 z, ∃ᶠ w in 𝓝[≠] z, ∀ v ∈ U, F v = F w → v = w) :
    deriv F z ≠ 0 := by
  obtain ⟨U,hU,hq⟩ := hu
  have hz := mem_of_mem_nhds hU
  have hpunct : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  have hn : ¬ ∀ᶠ w in 𝓝 z, F w = F z := by
    intro he
    obtain ⟨w,hw,hneq,he'⟩ := (hq.and_eventually
      (hpunct.and (he.filter_mono nhdsWithin_le_nhds))).exists
    exact hneq (hw z hz he'.symm).symm
  obtain ⟨n,hp,c,hc,A,hA,hD,hfA⟩ := local_power_coordinate hf hn
  rcases (show 1 ≤ n from hp).eq_or_lt with h₁|h₁
  · subst n
    have hd := (hD.hasDerivAt.mul_const c).add_const (F z)
    have he : F =ᶠ[𝓝 z] (fun w => A w * c + F z) := by
      filter_upwards [hfA] with v hv
      rw [pow_one] at hv
      exact sub_eq_iff_eq_add.mp hv
    exact (hd.congr_of_eventuallyEq he).deriv.trans_ne (by simpa using hc)
  let ω := exp (2 * (π:ℂ) * I / n)
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hp.ne'
  let S := U ∩ {v | F v - F z = A v ^ n * c}
  have hs : S ∈ 𝓝 z := inter_mem hU hfA
  have hi : A '' S ∈ 𝓝 (A z) := by
    rw [← hD.map_nhds_eq one_ne_zero]
    exact image_mem_map hs
  have hrot : ∀ᶠ w in 𝓝 z, ω * A w ∈ A '' S := by
    have h₀ : ω * A z = A z := by rw [hA,mul_zero]
    have ht : ContinuousAt (fun w => ω * A w) z := continuousAt_const.mul hD.hasDerivAt.continuousAt
    exact ht.eventually (show ∀ᶠ x in 𝓝 (ω*A z), x ∈ A '' S by rw [h₀]; exact hi)
  obtain ⟨w,hw,hneq,he,hw'⟩ := (hq.and_eventually
    (hpunct.and ((hfA.and hrot).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,⟨hv,hv'⟩,ha⟩ := hw'
  change F v - F z = A v ^ n * c at hv'
  have heq : F v = F w := by
    suffices F v - F z = F w - F z from sub_left_inj.mp this
    rw [hv',he,ha,mul_pow,hω.pow_eq_one,one_mul]
  have hne : A w ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne',zero_mul,sub_eq_zero] at he
    exact hneq (hw z hz he.symm).symm
  rw [hw v hv heq] at ha
  have heω : ω * A w = 1 * A w := by rw [one_mul]; exact ha.symm
  exact ((hω.ne_one h₁) (mul_right_cancel₀ hne heω)).elim

end TetrationEnergy.Single.Orbit
