import TetrationEnergy.Single.Orbit.OrbitRoute
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! A second welding on the closed strip. Its boundary derivative is
obtained by continuity of the interior derivative. Differentiating the
seam relation on the real axis then gives the two matching derivatives.
No continuation of ψ to a wider strip is assumed. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Filter Topology Fixed
open scoped Real ComplexConjugate

variable {L : ℝ} {z w : ℂ} {ψ D : ℂ → ℂ}

def slice (b : ℝ → ℝ) := {z : ℂ | z.im ∈ Ico (b z.re) (b z.re + 2*π)}

theorem exp_slice (b : ℝ → ℝ) : BijOn Complex.exp (slice b) {0}ᶜ := by
  refine ⟨fun v _ => Complex.exp_ne_zero v,?_,?_⟩
  · intro u hu v hv he
    have hr := re_eq_re_of_cexp_eq_cexp he
    obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp he
    have h₀ : v.im + (0:ℤ) • (2*π) ∈ Ico (b v.re) (b v.re + 2*π) := by
      simpa [slice] using hv
    have hₙ : v.im + n • (2*π) ∈ Ico (b v.re) (b v.re + 2*π) := by
      change u.im ∈ Ico (b u.re) (b u.re + 2*π) at hu
      rw [hr,hn] at hu
      simpa [two_mul,mul_add] using hu
    have e := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos v.im (b v.re)).unique hₙ h₀
    simpa [e] using hn
  · intro z hz
    let v := Complex.log z
    obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos v.im (b v.re)
    refine ⟨v + n*(2*π*I),?_,?_⟩
    · simpa [slice,two_mul,mul_add] using hn
    · rw [Complex.exp_periodic.int_mul n]
      exact Complex.exp_log hz

/-- The derivative field D is specified on the closed strip, even though ψ
is initially known to be holomorphic only at interior points. -/
structure Sewing (L : ℝ) (ψ D : ℂ → ℂ) : Prop where
  cont : ContinuousOn ψ (core L)
  slopes : ContinuousOn D (core L)
  interior : ∀ z ∈ Warp.flat 0 (θ L), HasDerivAt ψ (D z) z
  ne : ∀ z ∈ core L, D z ≠ 0
  seam : ∀ t : ℝ, ψ (advance L t) = ψ t + 2*(π:ℂ)*I
  fundamental : ∃ b, BijOn ψ (half L) (slice b)
  reflect : ∀ z ∈ half L, ψ (-conj z) = -conj (ψ z)

theorem closed_derivative {l r : ℝ} (ho : l < r)
    (hc : ContinuousOn ψ (Warp.closedFlat l r)) (hD : ContinuousOn D (Warp.closedFlat l r))
    (hd : ∀ v ∈ Warp.flat l r, HasDerivAt ψ (D v) v)
    (hz : z ∈ Warp.closedFlat l r) :
    HasDerivWithinAt ψ (D z) (Warp.closedFlat l r) z := by
  let A (v : ℂ) := v • ContinuousLinearMap.id ℝ ℂ
  have he (v : ℂ) : (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ = A v := by
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm y v
  have ha : Continuous A := continuous_id.smul continuous_const
  have ht : Tendsto (fun u => fderiv ℝ ψ u) (𝓝[Warp.flat l r] z) (𝓝 (A (D z))) := by
    refine ((ha.tendsto _).comp ((hD z hz).tendsto.mono_left
      (nhdsWithin_mono _ (Warp.flat_subset _ _)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Function.comp_apply,((hd u hu).hasFDerivAt.restrictScalars ℝ).fderiv,he]
  have hc' := closure_minimal (Warp.flat_subset l r) (Warp.flat_closed l r)
  have h' := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (show DifferentiableOn ℝ ψ (Warp.flat l r) from fun u hu =>
      ((hd u hu).differentiableAt.restrictScalars ℝ).differentiableWithinAt)
    (Warp.flat_convex l r) (Warp.flat_open l r)
    (fun u hu => (hc u (hc' hu)).mono (Warp.flat_subset l r)) ht
  exact ((h'.of_restrictScalars ℝ (he _)).mono (Warp.closedFlat_subset_closure ho))

theorem real_half (h : Certificate L) (t : ℝ) : (t:ℂ) ∈ half L := by
  change (t:ℂ).im ∈ Ico _ _
  rw [ofReal_im]
  exact left_mem_Ico.mpr h.root.angle.1

theorem real_advanced (h : Certificate L) (t : ℝ) : advance L t ∈ core L := by
  change (advance L t).im ∈ Icc _ _
  rw [advance_real h,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add]
  exact right_mem_Icc.mpr h.root.angle.1.le

namespace Sewing

theorem exp_bijective (p : Sewing L ψ D) : BijOn (Complex.exp ∘ ψ) (half L) {0}ᶜ := by
  obtain ⟨b,hb⟩ := p.fundamental
  exact (exp_slice b).comp hb

theorem within (p : Sewing L ψ D) (h : Certificate L) (hz : z ∈ core L) :
    HasDerivWithinAt ψ (D z) (core L) z :=
  closed_derivative h.root.angle.1 p.cont p.slopes p.interior hz

theorem seam_slope (p : Sewing L ψ D) (h : Certificate L) (t : ℝ) :
    D (advance L t) * deriv (G L) t = D t := by
  have ht := half_core L (real_half h t)
  have h₁ : HasDerivAt (fun s : ℝ => ψ (advance L s))
      (D (advance L t) * deriv (G L) t) t :=
    (p.within h (real_advanced h t)).comp_hasDerivAt t
      (advance_deriv h (core_zone h ht)).hasDerivAt.comp_ofReal
      (Eventually.of_forall (real_advanced h))
  have h₂ : HasDerivAt (fun s : ℝ => ψ s) (D t) t := by
    have hh := (p.within h ht).comp_hasDerivAt t ofRealCLM.hasDerivAt
      (Eventually.of_forall fun s => half_core L (real_half h s))
    simpa only [ofRealCLM_apply,ofReal_one,mul_one] using! hh
  exact h₁.unique ((h₂.add_const (2*(π:ℂ)*I)).congr_of_eventuallyEq
    (Eventually.of_forall p.seam))

end Sewing
end TetrationEnergy.Single.Orbit
