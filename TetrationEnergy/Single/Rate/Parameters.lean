import TetrationEnergy.Single.Rate.Basic

/-! Spectral parameters for the two certified fixed points. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}


def mode (u δ : ℝ) : ℂ := 2*(π:ℂ)*I / Strip.delta u δ

structure Parameters (d u δ ν : ℝ) : Prop where
  horizontal : u ∈ Icc 0.295 0.52
  vertical : δ ∈ Icc 1.28 1.68
  lower : 1/2 ≤ d
  exponent : 4 < ν
  formula : (mode u δ).re = ν-1

namespace Parameters

theorem shift (h : Parameters d u δ ν) : (Strip.delta u δ).im ∈ Ioo (0:ℝ) π := by
  rw [Strip.delta_im]
  exact ⟨by linarith [h.vertical.1],by linarith [h.vertical.2,pi_gt_three]⟩

theorem period (h : Parameters d u δ ν) :
    mode u δ * Strip.delta u δ = 2*(π:ℂ)*I := by
  have hn : Strip.delta u δ ≠ 0 := fun he => (ne_of_gt h.shift.1)
    ((congrArg Complex.im he).trans Complex.zero_im)
  exact div_mul_cancel₀ _ hn

theorem mode_re (h : Parameters d u δ ν) : (mode u δ).re = (ν-2)+1 := by
  rw [h.formula]; ring

theorem positive (h : Parameters d u δ ν) : 1 < (mode u δ).re := by
  rw [h.formula]; linarith [h.exponent]

theorem certified (h : Fixed.Certificate L) :
    Parameters (Fixed.β L).re (Fixed.u L) (Fixed.δ L) (Fixed.ν L) := by
  refine ⟨⟨h.horizontal.1.le,h.horizontal.2.le⟩,⟨h.vertical.1.le,h.vertical.2.le⟩,
    by linarith [h.d.1],h.nu,?_⟩
  rw [mode,Strip.delta,Fixed.u,Fixed.δ,Complex.re_add_im]
  exact h.end_exponent

end Parameters

theorem innerBand {D : ℂ} (hd : D.im ∈ Ioo (0:ℝ) π) :
    ∃ a b : ℝ, 0 < a ∧ b < π ∧ D.im < b-a := by
  exact ⟨(π-D.im)/4,π-(π-D.im)/4,by linarith [hd.2],by linarith [hd.2],by linarith [hd.2]⟩

end TetrationEnergy.Single.Rate
