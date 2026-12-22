import TetrationEnergy.WeldingModes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Consequence of the four-component estimate on the full real frequency line. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Welding

open Filter MeasureTheory Topology Real

def sizeAt (l b c r : ℝ → ℂ) (s : ℝ) := traceMass (l s) (b s) (c s) (r s)
def formAt (l b c r : ℝ → ℂ) (s : ℝ) := traceEnergy (l s) (b s) (c s) (r s)
def errorAt (u δ : ℝ) (l b c r : ℝ → ℂ) (s : ℝ) :=
  Complex.normSq (b s - shift u δ s * l s) + Complex.normSq (c s - (shift u δ s)⁻¹ * r s)

theorem integral_bound {u δ : ℝ} (hu : 0.295 ≤ u) (hU : u ≤ 0.52)
    (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) (l b c r : ℝ → ℂ)
    (hc : ∀ᵐ s : ℝ, c s = exp (-π*s) * l s)
    (hr : ∀ᵐ s : ℝ, r s = exp (-π*s) * b s)
    (hm : Integrable (sizeAt l b c r))
    (he : Integrable (formAt l b c r))
    (hε : Integrable (errorAt u δ l b c r)) :
    (∫ s : ℝ, sizeAt l b c r s) ≤
      200 * (∫ s : ℝ, formAt l b c r s) + 72004 * (∫ s : ℝ, errorAt u δ l b c r s) := by
  have ha := he.const_mul (200 : ℝ)
  have hb := hε.const_mul (72004 : ℝ)
  calc
    _ ≤ ∫ s : ℝ, 200 * formAt l b c r s + 72004 * errorAt u δ l b c r s := by
      apply integral_mono_ae hm (ha.add hb)
      filter_upwards [hc,hr] with s hs ht
      exact approx_mode hu hU hd hD s _ _ _ _ hs ht
    _ = _ := by rw [integral_add ha hb, integral_const_mul, integral_const_mul]

theorem no_concentration {u δ : ℝ} (hu : 0.295 ≤ u) (hU : u ≤ 0.52)
    (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) (l b c r : ℕ → ℝ → ℂ)
    (hc : ∀ k, ∀ᵐ s : ℝ, c k s = exp (-π*s) * l k s)
    (hr : ∀ k, ∀ᵐ s : ℝ, r k s = exp (-π*s) * b k s)
    (hm : ∀ k, Integrable (sizeAt (l k) (b k) (c k) (r k)))
    (he : ∀ k, Integrable (formAt (l k) (b k) (c k) (r k)))
    (hε : ∀ k, Integrable (errorAt u δ (l k) (b k) (c k) (r k)))
    (tE : Tendsto (fun k => ∫ s : ℝ, formAt (l k) (b k) (c k) (r k) s) atTop (𝓝 0))
    (tε : Tendsto (fun k => ∫ s : ℝ, errorAt u δ (l k) (b k) (c k) (r k) s) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ s : ℝ, sizeAt (l k) (b k) (c k) (r k) s) atTop (𝓝 0) := by
  have ht := (tE.const_mul (200 : ℝ)).add (tε.const_mul (72004 : ℝ))
  rw [mul_zero, mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro k
    apply integral_nonneg
    intro s
    exact add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  · exact fun k => integral_bound hu hU hd hD _ _ _ _ (hc k) (hr k) (hm k) (he k) (hε k)

end TetrationEnergy.Welding
