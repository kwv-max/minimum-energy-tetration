import TetrationEnergy.Single.Geometry.Lens

/-!
# Real points in the two charts

A real point of the lens has purely imaginary strip coordinate, hence
belongs to the second chart by its central height bounds. Injectivity of
that chart and conjugation symmetry then select the real logarithm on
the first chart, including the two ends of the interval [0,m].
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp
open scoped Real ComplexConjugate
variable {L T x : ℝ} {σ : ℂ → ℂ} {z : ℂ}

theorem real_exp_mem_lens (h : Certificate L) (hx : x ∈ Icc 0 (m L)) :
    (Real.exp (L*x) : ℂ) ∈ lens L := by
  rw [ofReal_exp,ofReal_mul]
  exact exp_mem_lens h hx

theorem lens_preimage_real (h : Certificate L) (hz : z ∈ core L)
    (hr : conj (J₀ L z) = J₀ L z) : z.re = 0 := by
  have hm : -conj z ∈ core L := by
    simpa [core,closedFlat] using hz
  have he := (fundamental_bijective h).injOn hm hz ((Maps.J_reflect L z).trans hr)
  have h' := congrArg Complex.re he
  rw [neg_re,conj_re] at h'
  linarith

namespace Shape
variable (s : Shape L T σ)
include s

theorem real_lens_mem_Y (hx : (x:ℂ) ∈ lens L) :
    (x:ℂ) ∈ image L (Maps.X L T σ) '' disk := by
  obtain ⟨z,hz,he⟩ := hx
  have hr := lens_preimage_real s.certificate hz (by rw [he,conj_ofReal])
  rw [s.Y_image]
  exact ⟨z,s.center_Y hz (by rw [hr,abs_zero]; norm_num),he⟩

theorem real_mem_Y (hx : x ∈ Icc (m L) ‖P L‖) :
    (x:ℂ) ∈ image L (Maps.X L T σ) '' disk :=
  s.real_lens_mem_Y ((lens_real s.certificate).mpr hx)

theorem real_mem_X (hx : x ∈ Icc 0 (m L)) :
    (x:ℂ) ∈ Maps.X L T σ '' disk := by
  obtain ⟨w,hw,he⟩ := s.real_lens_mem_Y (real_exp_mem_lens s.certificate hx)
  have hw' : conj w ∈ disk := by simpa [disk,mem_ball_zero_iff] using hw
  have hr : conj w = w := by
    apply s.Y_inj hw' hw
    rw [s.Y_reflect (ball_subset_away _ hw),he,conj_ofReal]
  have hc := s.X_reflect (ball_subset_away _ hw)
  rw [hr] at hc
  have hreal := conj_eq_iff_re.mp hc.symm
  have ht := congrArg norm he
  rw [image,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  have hm : (Maps.X L T σ w).re = x := mul_left_cancel₀ s.certificate.root.Lpos.ne' (Real.exp_injective ht)
  exact ⟨w,hw,hreal.symm.trans (congrArg Complex.ofReal hm)⟩

theorem initial_segment :
    ∀ x ∈ Icc 0 (m L), (x:ℂ) ∈ Maps.X L T σ '' disk :=
  fun _ => s.real_mem_X

theorem alpha_initial (ψ : ℂ → ℂ) (hx : x ∈ Icc 0 (m L)) :
    alpha L T σ ψ (Real.exp (L*x)) = alpha L T σ ψ x + 1 :=
  s.alpha_abel ψ (s.real_mem_X hx)

end Shape
end TetrationEnergy.Single.Orbit
