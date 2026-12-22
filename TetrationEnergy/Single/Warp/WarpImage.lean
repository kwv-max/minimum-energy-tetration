import TetrationEnergy.Single.Warp.WarpOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The angle ordering is enough for all three charts to be injective
modulo the imaginary period. Before the final Möbius map, the complement
of the closed outer image in the punctured plane is the union of the two
open inner images. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Real
open Complex (I)

variable {σ : ℂ → ℂ} {T : ℝ}

def slice (t : ℝ → ℝ) := {z : ℂ | z.im ∈ Ioc (t z.re - 2*π) (t z.re)}

theorem exp_bijective_slice (t : ℝ → ℝ) : BijOn Complex.exp (slice t) {0}ᶜ := by
  refine ⟨fun z _ => Complex.exp_ne_zero z,?_,?_⟩
  · intro z hz w hw he
    have hr := Complex.re_eq_re_of_cexp_eq_cexp he
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have h₀ : w.im + (0:ℤ) • (2*π) ∈ Ioc (t w.re - 2*π) (t w.re - 2*π + 2*π) := by
      simpa [slice] using hw
    have hₙ : w.im + n • (2*π) ∈ Ioc (t w.re - 2*π) (t w.re - 2*π + 2*π) := by
      change z.im ∈ Ioc (t z.re - 2*π) (t z.re) at hz
      rw [hr,hn] at hz
      simpa [two_mul,mul_add] using hz
    have e := (existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos w.im
      (t w.re - 2*π)).unique hₙ h₀
    simpa [e] using hn
  · intro z hz
    let w := Complex.log z
    obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos w.im (t w.re - 2*π)
    refine ⟨w + n*(2*π*I),?_,?_⟩
    · rw [sub_add_cancel] at hn
      simpa [slice,two_mul,mul_add] using hn
    · rw [Complex.exp_periodic.int_mul n]
      exact Complex.exp_log hz

def closedRegionZ (σ : ℂ → ℂ) (T : ℝ) :=
  closedBand (fun r => profile σ r T) (fun r => profile σ r (T+π))

theorem closedRegionZ_subset (ho : ∀ r, OrderAt σ T r) :
    closedRegionZ σ T ⊆ slice (fun r => profile σ r (T+π)) := by
  intro z hz
  obtain ⟨h₁,h₂,h₃,_⟩ := ho z.re
  exact ⟨((h₁.trans h₂).trans h₃).trans_le hz.1,hz.2⟩

theorem regionU_complement (ho : ∀ r, OrderAt σ T r) :
    regionU σ T = slice (fun r => profile σ r (T+π)) \ closedRegionZ σ T := by
  apply Set.ext
  intro z
  have hm := (ho z.re).middle
  constructor
  · intro hz
    exact ⟨⟨hz.1,(hz.2.trans hm).le⟩,fun h => hz.2.not_ge h.1⟩
  · rintro ⟨hz,hn⟩
    exact ⟨hz.1,lt_of_not_ge fun h => hn ⟨h,hz.2⟩⟩

theorem exp_complement (ho : ∀ r, OrderAt σ T r) :
    Complex.exp '' regionU σ T = {0}ᶜ \ Complex.exp '' closedRegionZ σ T := by
  have hb := exp_bijective_slice (fun r => profile σ r (T+π))
  rw [regionU_complement ho,hb.injOn.image_sdiff_subset (closedRegionZ_subset ho),hb.image_eq]

theorem exp_inj_U (ho : ∀ r, OrderAt σ T r) : InjOn Complex.exp (regionU σ T) := by
  rw [regionU_complement ho]
  exact (exp_bijective_slice _).injOn.mono sdiff_subset

theorem exp_inj_Z (ho : ∀ r, OrderAt σ T r) : InjOn Complex.exp (closedRegionZ σ T) :=
  (exp_bijective_slice _).injOn.mono (closedRegionZ_subset ho)

theorem exp_inj_X (ho : ∀ r, OrderAt σ T r) : InjOn Complex.exp (regionX σ T) :=
  (exp_inj_U ho).mono (by rw [← region_union ho]; exact subset_union_left)

theorem exp_inj_Y (ho : ∀ r, OrderAt σ T r) : InjOn Complex.exp (regionY σ T) :=
  (exp_inj_U ho).mono (by rw [← region_union ho]; exact subset_union_right)

theorem exp_down (σ : ℂ → ℂ) : Complex.exp ∘ (down ∘ σ) = Complex.exp ∘ σ := by
  funext z
  exact Complex.exp_periodic.sub_eq (σ z)

namespace Horizontal
variable (m : Horizontal (T-π) (T+2*π) σ) (ho : ∀ r, OrderAt σ T r)
include m ho

theorem chartX : InjOn (Complex.exp ∘ σ) (flat (T+π) (T+2*π)) := by
  rw [← exp_down]
  exact (exp_inj_X ho).comp m.imageX.injOn m.imageX.mapsTo

theorem chartY : InjOn (Complex.exp ∘ σ) (flat (T-π) T) :=
  (exp_inj_Y ho).comp m.imageY.injOn m.imageY.mapsTo

theorem chartZ : InjOn (Complex.exp ∘ σ) (closedFlat T (T+π)) :=
  (exp_inj_Z ho).comp m.closed_imageZ.injOn m.closed_imageZ.mapsTo

theorem chart_union :
    (Complex.exp ∘ σ) '' flat (T+π) (T+2*π) ∪ (Complex.exp ∘ σ) '' flat (T-π) T =
      {0}ᶜ \ (Complex.exp ∘ σ) '' closedFlat T (T+π) := by
  calc
    _ = Complex.exp '' regionX σ T ∪ Complex.exp '' regionY σ T := by
      rw [← m.imageX.image_eq,← m.imageY.image_eq,← image_comp,← image_comp,exp_down]
    _ = _ := by
      rw [← image_union,region_union ho,exp_complement ho,image_comp,m.closed_imageZ.image_eq]
      rfl

theorem chart_overlap :
    (Complex.exp ∘ σ) '' flat (T+π) (T+2*π) ∩ (Complex.exp ∘ σ) '' flat (T-π) T =
      Complex.exp '' overlap σ T := by
  have hx : regionX σ T ⊆ regionU σ T := by rw [← region_union ho]; exact subset_union_left
  have hy : regionY σ T ⊆ regionU σ T := by rw [← region_union ho]; exact subset_union_right
  rw [← region_overlap ho,(exp_inj_U ho).image_inter hx hy,← m.imageX.image_eq,
    ← m.imageY.image_eq,← image_comp,← image_comp,exp_down]

end Horizontal
end TetrationEnergy.Single.Warp
