import TetrationEnergy.Single.Sobolev.SobolevSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! On (0,1), the distributional definition using compactly supported smooth
tests agrees with the zero-boundary C¹ tests of the derivative tuple. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- The distributional derivative on (0,1), tested against C∞ functions with
compact support in the open interval. The endpoints have zero volume. -/
def WeakDerivative (f g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0:ℝ) 1 →
    (∫ x, deriv φ x * f x ∂μ) + (∫ x, φ x * g x ∂μ) = 0

namespace Sobolev

private lemma compact {φ : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo 0 1) : HasCompactSupport φ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)

private lemma support_bounds {φ : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo 0 1) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ tsupport φ ⊆ Icc a b := by
  by_cases h : (tsupport φ).Nonempty
  · have hc : IsCompact (tsupport φ) := compact hs
    obtain ⟨a,ha⟩ := hc.exists_isLeast h
    obtain ⟨b,hb⟩ := hc.exists_isGreatest h
    exact ⟨a,b,(hs ha.1).1,(hs hb.1).2,fun _ ht => ⟨ha.2 ht,hb.2 ht⟩⟩
  · exact ⟨1,0,zero_lt_one,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- Every smooth test of integral zero is itself the derivative of a smooth test. -/
private lemma test_primitive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo 0 1) (hz : ∫ x, φ x ∂μ = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo 0 1 ∧ deriv ψ = φ := by
  let ψ := fun x => ∫ t in (0:ℝ)..x, φ t
  have hd (x : ℝ) : HasDerivAt ψ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable _ _)
      (hφ.continuous.stronglyMeasurableAtFilter _ _) hφ.continuous.continuousAt
  have he : deriv ψ = φ := funext fun x => (hd x).deriv
  refine ⟨ψ,contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,he.symm ▸ hφ⟩,?_,he⟩
  obtain ⟨a,b,ha,hb,hbds⟩ := support_bounds hs
  suffices h : Function.support ψ ⊆ Icc a b from
    (closure_minimal h isClosed_Icc).trans (Icc_subset_Ioo ha hb)
  intro x hx
  change ψ x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    have h0 : EqOn φ (fun _ => 0) (uIcc 0 x) := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      intro hy'
      exact (max_lt ha h).not_ge ((hbds hy').1.trans hy.2)
    simp only [ψ,intervalIntegral.integral_congr h0,intervalIntegral.integral_zero]
  · by_contra! h
    apply hx
    have h0 : EqOn φ (fun _ => 0) (uIcc 1 x) := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      intro hy'
      exact (lt_min hb h).not_ge (hy.1.trans (hbds hy').2)
    have h1 : (∫ t in (0:ℝ)..1, φ t) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact hz
    unfold ψ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.continuous.intervalIntegrable 0 1) (hφ.continuous.intervalIntegrable 1 x),
      h1,intervalIntegral.integral_congr h0,intervalIntegral.integral_zero,zero_add]

private lemma bump :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo 0 1 ∧ 0 < ∫ x, ψ x ∂μ := by
  obtain ⟨ψ,hs,_,hd,hb,hv⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Ioo_mem_nhds (show (0:ℝ) < 1/2 by norm_num) (by norm_num : (1:ℝ)/2 < 1))
  refine ⟨ψ,hd,hs,?_⟩
  have h := intervalIntegral.integral_pos zero_lt_one hd.continuous.continuousOn
    (fun t _ => (hb (mem_range_self t)).1) ⟨1/2,by constructor <;> norm_num,by rw [hv]; norm_num⟩
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
  exact h

private lemma sub_support {φ ψ : ℝ → ℝ} (hφ : tsupport φ ⊆ Ioo 0 1)
    (hψ : tsupport ψ ⊆ Ioo 0 1) (a : ℝ) :
    tsupport (fun x => φ x - a * ψ x) ⊆ Ioo 0 1 := by
  refine Subset.trans ?_ (union_subset hφ hψ)
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_contra h
  rw [mem_union,not_or] at h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h.1,image_eq_zero_of_notMem_tsupport h.2])

/-- An L² function with zero distributional derivative is constant. -/
private lemma constant_of_weak_zero {w : ℝ → ℝ} (hw : MemLp w 2 μ)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x, deriv φ x * w x ∂μ = 0) :
    ∃ c : ℝ, w =ᵐ[μ] fun _ => c := by
  obtain ⟨ψ,hs,hψ,hp⟩ := bump
  let c := (∫ x, ψ x * w x ∂μ) / ∫ x, ψ x ∂μ
  refine ⟨c,?_⟩
  have hint : Integrable (fun x => w x - c) μ :=
    (hw.integrable (by norm_num)).sub (integrable_const c)
  have he : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 → w x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => w x - c) (hint.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ _ hsup
    let a := (∫ x, φ x ∂μ) / ∫ x, ψ x ∂μ
    have hi := (mem_unit hφ.continuous).integrable (by norm_num)
    have hj := (mem_unit hs.continuous).integrable (by norm_num)
    have hz : (∫ x, φ x - a * ψ x ∂μ) = 0 := by
      rw [integral_sub hi (hj.const_mul a),integral_const_mul,sub_eq_zero]
      exact (div_mul_cancel₀ _ hp.ne').symm
    obtain ⟨η,hη,hηs,hη'⟩ := test_primitive (hφ.sub (contDiff_const.mul hs))
      (sub_support hsup hψ a) hz
    have hh := h η hη hηs
    rw [hη'] at hh
    have hiw : Integrable (fun x => φ x * w x) μ := (mem_unit hφ.continuous).integrable_mul hw
    have hjw : Integrable (fun x => ψ x * w x) μ := (mem_unit hs.continuous).integrable_mul hw
    simp only [sub_mul,mul_assoc] at hh
    rw [integral_sub hiw (hjw.const_mul a),integral_const_mul,sub_eq_zero] at hh
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub hiw (hi.mul_const c),integral_mul_const,hh]
    unfold a c
    ring
  filter_upwards [ae_inside,he] with x hx he'
  exact sub_eq_zero.mp (he' hx)

theorem weakStep_iff_distribution (f g : H) :
    WeakStep f g ↔ WeakDerivative f g := by
  have fw (a b : H) (h : WeakStep a b) : WeakDerivative a b := by
    intro φ hφ _ hsup
    have hc : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsup h).1.false
    have h1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsup h).2.false
    let q : Test := ⟨φ,hc,h0,h1,mem_unit hφ.continuous,mem_unit (hc.continuous_deriv le_rfl)⟩
    have ht := h q
    rw [inner_integral q.mem'.coeFn_toLp (Filter.EventuallyEq.rfl : ⇑a =ᵐ[μ] ⇑a),
      inner_integral q.mem.coeFn_toLp (Filter.EventuallyEq.rfl : ⇑b =ᵐ[μ] ⇑b),
      intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at ht
    exact ht
  refine ⟨fw f g,?_⟩
  intro h
  have hv := fw (integrated 0 g) g (integrated_weak 0 g)
  have hw : MemLp (fun x => f x - integrated 0 g x) 2 μ :=
    (Lp.memLp f).sub (Lp.memLp (integrated 0 g))
  have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x, deriv φ x * (f x - integrated 0 g x) ∂μ = 0 := by
    intro φ hφ hs
    have h₁ := h φ hφ (compact hs) hs
    have h₂ := hv φ hφ (compact hs) hs
    have hmem := mem_unit (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have hi : Integrable (fun x => deriv φ x * f x) μ := hmem.integrable_mul (Lp.memLp f)
    have hj : Integrable (fun x => deriv φ x * integrated 0 g x) μ :=
      hmem.integrable_mul (Lp.memLp (integrated 0 g))
    simp only [mul_sub]
    rw [integral_sub hi hj]
    linarith
  obtain ⟨c,hc⟩ := constant_of_weak_zero hw hz
  apply (weakStep_iff _ _).mpr
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [hc,integrated_ae c g,integrated_ae 0 g] with x hx he he'
  rw [he,anti]
  rw [he',anti,zero_add] at hx
  exact sub_eq_iff_eq_add.mp hx

end Sobolev

theorem WeakDerivative.congr {f g a b : ℝ → ℝ} (h : WeakDerivative f g)
    (hf : f =ᵐ[μ] a) (hg : g =ᵐ[μ] b) : WeakDerivative a b := by
  intro φ hφ hc hs
  have e₁ : (∫ x, deriv φ x * a x ∂μ) = ∫ x, deriv φ x * f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  have e₂ : (∫ x, φ x * b x ∂μ) = ∫ x, φ x * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  rw [e₁,e₂,h φ hφ hc hs]
end TetrationEnergy.Single
