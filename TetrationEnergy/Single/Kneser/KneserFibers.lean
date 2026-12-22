import TetrationEnergy.Single.Kneser.KneserBand
import TetrationEnergy.Single.Conformal.Critical

/-! A critical point cannot sit on the graph. Every nearby point of
the graph has a unique preimage on the union of the two adjacent closed
periods, whereas a ramification point forces local multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit.BandLift
open Set Filter Topology Complex Warp
open scoped Real

variable {b : ℝ → ℝ} {F : ℂ → ℂ} {z : ℂ} (p : BandLift b F)
include p

theorem continuous_b : Continuous b := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  simpa [Real.dist_eq] using p.lip

theorem derivative_shift : Function.Periodic (deriv F) period := by
  intro w
  have hh := ((p.diff (w+period)).hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const period))
  have he : F ∘ (fun z => z + period) = fun z => F z + period := funext p.shift
  rw [he,mul_one] at hh
  exact hh.unique ((p.diff w).hasDerivAt.add_const period)

theorem fiber_on_edge (hz : z.im = b z.re) :
    ∃ U ∈ 𝓝 z, ∃ᶠ w in 𝓝[≠] z, ∀ v ∈ U, F v = F w → v = w := by
  let U := {w : ℂ | |w.im-b w.re| < 2*π}
  have ho : IsOpen U := isOpen_lt (continuous_im.sub
    (p.continuous_b.comp continuous_re)).abs continuous_const
  have hz' : z ∈ U := by simpa [U,hz] using Real.two_pi_pos
  refine ⟨U,ho.mem_nhds hz',?_⟩
  let f := fun t => point t (b t)
  have hc : Continuous f := by
    have hh := p.continuous_b
    unfold f point
    fun_prop
  have he : f z.re = z := by simp [f,← hz]
  have ht : Tendsto f (𝓝[≠] z.re) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h₁ := (hc.continuousWithinAt (x := z.re) (s := {z.re}ᶜ)).tendsto
      rwa [he] at h₁
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro hq
      exact ht (by rw [← hq];simp [f])
  have hs (w : ℂ) (hw : w.im = b w.re) (v : ℂ) (hv : v ∈ U) (he : F v = F w) :
      v = w := by
    change |v.im-b v.re| < 2*π at hv
    have h' := abs_lt.mp hv
    rcases le_total (b v.re) v.im with h|h
    · exact p.inj (show v ∈ closedBand b (upper b) from ⟨h,by
        rw [upper]; linarith only [h'.2]⟩)
        (show w ∈ closedBand b (upper b) from ⟨hw.ge,by
          rw [upper];linarith only [hw,Real.pi_pos]⟩) he
    · have hm (a : ℂ) (hl : -(2*π) < a.im-b a.re) (hu : a.im ≤ b a.re) :
          a + period ∈ closedBand b (upper b) := by
        simp [closedBand,upper,period]
        constructor <;> linarith only [hl,hu]
      exact add_right_cancel (p.inj (hm v h'.1 h)
        (hm w (by linarith only [hw,Real.pi_pos]) hw.le)
        (by rw [p.shift,p.shift,he]))
  intro hn
  obtain ⟨t,hq⟩ := (ht.eventually hn).exists
  exact hq (hs _ (by simp [f]))

theorem derivative_slice (hz : z ∈ slice b) : deriv F z ≠ 0 := by
  have ha : AnalyticAt ℂ F z := (p.diff.differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
  apply deriv_ne_of_frequent_fiber ha
  rcases hz.1.eq_or_lt with he|he
  · exact p.fiber_on_edge he.symm
  have hv := band_open p.continuous_b (show Continuous (upper b) from
    p.continuous_b.add continuous_const)
  have hm := hv.mem_nhds (show z ∈ band b (upper b) from ⟨he,hz.2⟩)
  refine ⟨_,hm,Eventually.frequently ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hm] with w hw v hv
  exact p.inj (band_subset _ _ hv) (band_subset _ _ hw)

theorem derivative_ne (z : ℂ) : deriv F z ≠ 0 := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.im (b z.re)
  have h : z + n*period ∈ slice b := by simpa [slice,period,two_mul,mul_add] using hn
  rw [← p.derivative_shift.int_mul n z]
  exact p.derivative_slice h

end TetrationEnergy.Single.Orbit.BandLift
