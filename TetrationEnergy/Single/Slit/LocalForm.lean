import TetrationEnergy.Single.Slit.Chord
import TetrationEnergy.Single.Slit.Iterate

/-! In a neighborhood of a lens point, evaluating an inverse translate
commutes with the signed exponential orbit. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


theorem across_chord (q : IsKneserAbel L A) (h : Certificate L)
    (hx : x ∈ lensHalf L) (he : x.re = m L) :
    ∀ᶠ y in 𝓝 x, y.re < m L → forward L y ∈ lensHalf L ∧
      A (forward L y) = A y + 1 := by
  have hc : ContinuousAt (fun y => (forward L y).re) x := by unfold forward; fun_prop
  filter_upwards [chord_germ q h hx he,hc.eventually
    (lt_mem_nhds (chord_image h hx he).2)] with y hy hy' h'
  refine ⟨(half_condition h).mpr ⟨hy'.le,?_⟩,hy⟩
  rw [forward,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,radius h,
    Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left h' h.root.Lpos

theorem translate_germ (q : IsKneserAbel L A) (h : Certificate L)
    (hx : x ∈ lensHalf L) (n : ℤ) :
    (fun y => tower L A (A y + n)) =ᶠ[𝓝 x] iterate L n := by
  obtain ⟨hl,hr⟩ := (half_condition h).mp hx
  have hm : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖P L‖ :=
    continuousAt_id.norm.eventually (gt_mem_nhds hr)
  rcases hl.eq_or_lt with he|he
  · have hc : ContinuousAt (fun y : ℂ => |((L:ℂ)*y).im|) x := by fun_prop
    filter_upwards [hm,across_chord q h hx he.symm,
      hc.eventually (gt_mem_nhds (half_angle h hx))] with y hy ha ha'
    by_cases hl' : m L ≤ y.re
    · exact tower_translate q ((half_condition h).mpr ⟨hl',hy⟩) n
    obtain ⟨ht,hu⟩ := ha (lt_of_not_ge hl')
    have hw := tower_translate q ht (n-1)
    rw [iterate_transport h ha' n,hu,Int.cast_sub,Int.cast_one,
      show A y+1 + ((n:ℂ)-1) = A y+n by ring] at hw
    exact hw
  filter_upwards [hm,continuous_re.continuousAt.eventually (lt_mem_nhds he)]
    with y hy hy'
  exact tower_translate q ((half_condition h).mpr ⟨hy'.le,hy⟩) n

end TetrationEnergy.Single.Slit
