import TetrationEnergy.Single.Slit.Represent

/-! Analytic Abel germs across the vertical edge of the lens. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


theorem half_im (h : Certificate L) (hx : x ∈ lensHalf L) : |x.im| < Y L := by
  obtain ⟨hr,hn⟩ := (half_condition h).mp hx
  have hs := pow_lt_pow_left₀ hn (norm_nonneg _) (show 2 ≠ (0:ℕ) by decide)
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply] at hs
  change x.re*x.re + x.im*x.im < m L*m L + Y L*Y L at hs
  have hu := mul_self_le_mul_self h.m_range.1.le hr
  have hp := zero_lt_one.trans h.Y_range.1
  rw [abs_lt]
  constructor <;> nlinarith only [hs,hu,hp]

theorem half_angle (h : Certificate L) (hx : x ∈ lensHalf L) :
    |((L:ℂ)*x).im| < π := by
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos h.root.Lpos]
  have ht := mul_lt_mul_of_pos_left (half_im h hx) h.root.Lpos
  rw [h.root.theta_eq] at ht
  exact ht.trans h.root.angle.2

theorem arc_strict (_h : Certificate L) (hx : x ∈ fundamental L) (hn : ‖x‖ = ‖P L‖) :
    m L < x.re := by
  refine lt_of_le_of_ne hx.1 fun he => ?_
  have hq := congrArg (fun r : ℝ => r^2) hn
  simp only [← normSq_eq_norm_sq,normSq_apply,P] at hq
  rw [he] at hq
  have hs : x.im = Y L ∨ x.im = -Y L :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith only [hq])
  rcases hs with hi|hi
  · exact hx.2.2.1 (Complex.ext he.symm hi)
  · exact hx.2.2.2 (Complex.ext he.symm (by rw [conj_im]; exact hi))

theorem chord_image (h : Certificate L) (hx : x ∈ lensHalf L) (he : x.re = m L) :
    forward L x ∈ fundamental L ∧ m L < (forward L x).re := by
  have hh : x ∈ range (fun t : ℝ => J₀ L t) := by
    rw [h.vertical_segment]
    exact ⟨he,half_im h hx⟩
  have hz : forward L x ∈ fundamental L := by
    obtain ⟨t,rfl⟩ := hh
    rw [forward,h.seam_identity,← advance_real h]
    exact (fundamental_bijective h).mapsTo (real_advanced h t)
  refine ⟨hz,arc_strict h hz ?_⟩
  rw [forward,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,he,radius h]

theorem chord_germ (q : IsKneserAbel L A) (h : Certificate L)
    (hx : x ∈ lensHalf L) (he : x.re = m L) :
    ∀ᶠ y in 𝓝 x, A (forward L y) = A y + 1 := by
  have hf : AnalyticAt ℂ (A ∘ forward L) x :=
    (q.analytic _ (chord_image h hx he).1).comp (f := forward L)
      (by unfold forward; fun_prop)
  have hg : AnalyticAt ℂ (fun y => A y+1) x :=
    (q.analytic _ (half_fundamental h hx)).add analyticAt_const
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  let g (t : ℝ) := x + (t:ℂ)*I
  have ht : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h₀ : ContinuousAt g 0 := by unfold g; fun_prop
      simpa [g] using! h₀.continuousWithinAt.tendsto (s := {(0:ℝ)}ᶜ)
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro hz
    exact ht (by simpa [g] using hz)
  apply ht.frequently
  have hm := (continuousAt_id.norm.eventually (gt_mem_nhds ((half_condition h).mp hx).2))
  have hh := (tendsto_nhdsWithin_iff.mp ht).1.eventually hm
  apply Eventually.frequently
  filter_upwards [hh] with t h'
  have he' : (g t).re = m L := by simp [g,he]
  have hu := (half_condition h).mpr (show m L ≤ (g t).re ∧ ‖g t‖ < ‖P L‖ from
    ⟨he'.ge,h'⟩)
  exact q.step _ (half_fundamental h hu) (chord_image h hu he').1

end TetrationEnergy.Single.Slit
