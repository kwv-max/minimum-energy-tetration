import TetrationEnergy.Single.Seams.SignWeldKernel

/-!
# Positivity of the imaginary part, including the seam

Pair the logarithmic integrals after translating the variable back to t.
All identities hold as absolutely convergent integrals, and the single
term t=x in the half-line formula may be discarded.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real ComplexConjugate
variable {L x y t : ℝ} {u : Cb} {b : Box}

def kernelTerm (L : ℝ) (u : Cb) (x y t : ℝ) := Jprime L t * partK u x y t

theorem kernel_int (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    Integrable (kernelTerm L u x y) := by
  have hi : Integrable (fun r => (logTerm L u x y r).re) := (log_int h hu x y).re
  have he (t : ℝ) : (logTerm L u x y (t + -x)).re = kernelTerm L u x y t := by
    rw [logTerm,show x+(t + -x) = t by ring,← sub_eq_add_neg,mul_re,
      ofReal_re,ofReal_im,zero_mul,sub_zero]
    rfl
  simpa only [he] using hi.comp_add_right (-x)

theorem logPart_re (h : Certificate L) (hu : mapsBox b u) (x y : ℝ) :
    (logPart L u x y).re = ∫ t in Ioi (0:ℝ), kernelTerm L u x y t + kernelTerm L u x y (-t) := by
  have hi : (∫ r, (logTerm L u x y r).re) = (logPart L u x y).re :=
    integral_re (log_int h hu x y)
  rw [← half_integral (kernel_int h hu x y),
    ← integral_add_left_eq_self (kernelTerm L u x y) x,← hi]
  congr 1
  funext r
  rw [kernelTerm,partK,add_sub_cancel_left,logTerm,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem scale_im_one (z : ℂ) : (scale 1 z).im = -z.re/(2*π) := by
  have he : scale 1 z = (z * -I)/((2*π:ℝ):ℂ) := by simp [scale]
  rw [he,div_ofReal_im]
  simp

def signDensity (L : ℝ) (u : Cb) (x y t : ℝ) := -Jprime L t * pairedK u x y t

/-- The paired formula A2 with the cosh − cos form of the log ratio. -/
theorem Solves.H_pair (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hx : 0 ≤ x) (y : ℝ) :
    IntegrableOn (signDensity L u x y) (Ioi (0:ℝ)) ∧
    (H L (h₀ L) 1 u x y).im =
      (∫ t in Ioi (0:ℝ), signDensity L u x y t) / (2*π) := by
  let f := kernelTerm L u x y
  let g := fun t => Jprime L t * capped u x t
  have hg : IntegrableOn g (Ioi (0:ℝ)) := capped_int h hu.1 hx
  have hi : Integrable f := kernel_int h hu.1 x y
  have hj : Integrable (fun t => f (-t)) := hi.comp_neg
  have hs : IntegrableOn (fun t => f t + f (-t)) (Ioi (0:ℝ)) := hi.integrableOn.add hj.integrableOn
  have he : signDensity L u x y =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (f t + f (-t)) - g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_diff x)] with t ht hn
    dsimp only [f,g]
    rw [signDensity,hu.pair_eq h hx ht hn,kernelTerm,kernelTerm,Jprime_odd]
    ring
  refine ⟨(integrable_congr he).mpr ((hi.integrableOn.add hj.integrableOn).sub hg),?_⟩
  rw [H,add_im,ofReal_im,zero_add,scale_im_one,sub_re,div_ofNat_re,neg_sub,
    hu.lin_capped h hx,logPart_re h hu.1,integral_congr_ae he,
    integral_sub hs hg]

theorem signDensity_pos (h : Certificate L) (hu : mapsBox b u) (hx : 0 < x)
    (ht : 0 < t) (hn : t ≠ x) (y : ℝ) : 0 < signDensity L u x y t :=
  mul_pos (neg_pos.mpr (Jprime_negative h ht)) (distanceGap_pos (path_re_pos hu hx)
    (path_re_pos hu ht) (fun he => hn ((path_seam hu).re_bijective.1.injective he)) _)

theorem Solves.H_pos (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hx : 0 < x) (y : ℝ) : 0 < (H L (h₀ L) 1 u x y).im := by
  obtain ⟨hi,he⟩ := hu.H_pair h hx.le y
  rw [he]
  apply div_pos _ (by positivity)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · have hm : 0 < volume (Ioi x) := by simp
    apply hm.trans_le
    apply measure_mono
    intro t ht
    have hp : x < t := ht
    exact ⟨(signDensity_pos h hu.1 hx (hx.trans hp) hp.ne' y).ne',hx.trans hp⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_diff x)] with t ht hn
    exact (signDensity_pos h hu.1 hx ht hn y).le

theorem Solves.H_neg (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hx : x < 0) (y : ℝ) : (H L (h₀ L) 1 u x y).im < 0 := by
  have hp := hu.H_pos h (neg_pos.mpr hx) y
  rwa [hu.H_reflect h abs_one (outer_bounds h),conj_im,neg_pos] at hp

end TetrationEnergy.Single.Weld
