import TetrationEnergy.Single.Warp.WarpHorizontal

/-! The four graphs in §5. The central estimates and the estimates at the
ends are separate inputs. The latter are only needed on the single graph
of prescribed real part. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Real
open Complex (I)

variable {σ : ℂ → ℂ} {T r θ : ℝ}

/-- A single ordered chain, with the upper chart translated down by 2π. -/
structure OrderAt (σ : ℂ → ℂ) (T r : ℝ) : Prop where
  first : profile σ r (T+π) - 2*π < profile σ r (T-π)
  overlap : profile σ r (T-π) < profile σ r (T+2*π) - 2*π
  last : profile σ r (T+2*π) - 2*π < profile σ r T
  middle : profile σ r T < profile σ r (T+π)

/-- The inner chart X uses this translated value. -/
def down (z : ℂ) := z - 2*(π:ℂ)*I

@[simp] theorem down_re (z : ℂ) : (down z).re = z.re := by simp [down]
@[simp] theorem down_im (z : ℂ) : (down z).im = z.im - 2*π := by simp [down]

theorem down_bijective (b t : ℝ → ℝ) :
    BijOn down (band b t) (band (fun r => b r - 2*π) (fun r => t r - 2*π)) := by
  refine ⟨?_,fun _ _ _ _ he => sub_left_inj.mp he,?_⟩
  · intro z hz
    simpa only [band,mem_setOf_eq,down_re,down_im,mem_Ioo,sub_lt_sub_iff_right] using hz
  · intro z hz
    refine ⟨z + 2*(π:ℂ)*I,?_,add_sub_cancel_right ..⟩
    simp [band] at hz ⊢
    constructor <;> linarith

def regionX (σ : ℂ → ℂ) (T : ℝ) :=
  band (fun r => profile σ r (T+π) - 2*π) (fun r => profile σ r (T+2*π) - 2*π)
def regionY (σ : ℂ → ℂ) (T : ℝ) :=
  band (fun r => profile σ r (T-π)) (fun r => profile σ r T)
def regionZ (σ : ℂ → ℂ) (T : ℝ) :=
  band (fun r => profile σ r T) (fun r => profile σ r (T+π))
def regionU (σ : ℂ → ℂ) (T : ℝ) :=
  band (fun r => profile σ r (T+π) - 2*π) (fun r => profile σ r T)
def overlap (σ : ℂ → ℂ) (T : ℝ) :=
  band (fun r => profile σ r (T-π)) (fun r => profile σ r (T+2*π) - 2*π)

namespace Horizontal
variable (m : Horizontal (T-π) (T+2*π) σ)
include m

theorem middle_order (r : ℝ) : profile σ r T < profile σ r (T+π) := by
  have := Real.pi_pos
  apply m.profile_mono
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

/-- The constants here are rational bounds, no floating point arithmetic is used. -/
theorem tail_order (r : ℝ)
    (hb : ∀ y ∈ Ioo (T-π) (T+2*π), ((deriv σ (source σ r y))⁻¹).re ∈ Icc 1.07 1.48) :
    OrderAt σ T r := by
  have := Real.pi_pos
  have h₁ : T-π ∈ Icc (T-π) (T+2*π) := left_mem_Icc.mpr (by linarith)
  have h₂ : T ∈ Icc (T-π) (T+2*π) := by constructor <;> linarith
  have h₃ : T+π ∈ Icc (T-π) (T+2*π) := by constructor <;> linarith
  have h₄ : T+2*π ∈ Icc (T-π) (T+2*π) := right_mem_Icc.mpr (by linarith)
  have hg {u v : ℝ} := m.profile_gap (u := u) (v := v) r (by norm_num : (0:ℝ) < 1.07) hb
  refine ⟨?_,?_,?_,m.middle_order r⟩
  · linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 1.07)).mp (hg h₁ h₃ h₃.1).2]
  · linarith [(div_le_iff₀ (by norm_num : (0:ℝ) < 1.48)).mp (hg h₁ h₄ h₁.2).1]
  · linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 1.07)).mp (hg h₂ h₄ h₂.2).2]

theorem central_order {H : ℝ} (hr : |r| ≤ 5.5)
    (h₁ : profile σ r (T+π) - 2*π < H + 0.003*|r|)
    (h₂ : profile σ r (T-π) ∈ Ioo (H + 0.003*5.5 + 0.07) (-0.03))
    (h₃ : profile σ r (T+2*π) - 2*π ∈ Ioo 0 θ)
    (h₄ : θ < profile σ r T) : OrderAt σ T r :=
  ⟨by linarith [h₂.1],by linarith [h₂.2,h₃.1],h₃.2.trans h₄,m.middle_order r⟩

theorem imageX : BijOn (down ∘ σ) (flat (T+π) (T+2*π)) (regionX σ T) := by
  have := Real.pi_pos
  exact (down_bijective _ _).comp
    (m.restrict (by linarith) le_rfl (by linarith : T+π < T+2*π)).bijective_open

theorem imageY : BijOn σ (flat (T-π) T) (regionY σ T) := by
  have := Real.pi_pos
  exact (m.restrict le_rfl (by linarith) (by linarith : T-π < T)).bijective_open

theorem imageZ : BijOn σ (flat T (T+π)) (regionZ σ T) := by
  have := Real.pi_pos
  exact (m.restrict (by linarith) (by linarith) (by linarith : T < T+π)).bijective_open

theorem closed_imageZ : BijOn σ (closedFlat T (T+π))
    (closedBand (fun r => profile σ r T) (fun r => profile σ r (T+π))) := by
  have := Real.pi_pos
  exact (m.restrict (by linarith) (by linarith) (by linarith : T < T+π)).bijective_closed

end Horizontal

theorem region_union (ho : ∀ r, OrderAt σ T r) : regionX σ T ∪ regionY σ T = regionU σ T := by
  apply Set.ext
  intro z
  obtain ⟨h₁,h₂,h₃,_⟩ := ho z.re
  simp only [regionX,regionY,regionU,mem_union,band,mem_setOf_eq,mem_Ioo]
  constructor
  · rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact ⟨h,h'.trans h₃⟩
    · exact ⟨h₁.trans h,h'⟩
  · rintro ⟨h,h'⟩
    rcases lt_or_ge (profile σ z.re (T-π)) z.im with hl|hl
    · exact Or.inr ⟨hl,h'⟩
    · exact Or.inl ⟨h,hl.trans_lt h₂⟩

theorem region_overlap (ho : ∀ r, OrderAt σ T r) : regionX σ T ∩ regionY σ T = overlap σ T := by
  apply Set.ext
  intro z
  obtain ⟨h₁,_,h₃,_⟩ := ho z.re
  exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨h₁.trans h.1,h.2⟩,⟨h.1,h.2.trans h₃⟩⟩⟩

theorem overlap_edges (ho : ∀ r, OrderAt σ T r) :
    closedBand (fun r => profile σ r (T-π)) (fun r => profile σ r (T+2*π) - 2*π) ⊆ regionU σ T :=
  fun z hz => ⟨(ho z.re).first.trans_le hz.1,hz.2.trans_lt (ho z.re).last⟩

end TetrationEnergy.Single.Warp
