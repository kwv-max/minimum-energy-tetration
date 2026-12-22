import TetrationEnergy.Single.Band.BandCount

/-! Differentiation of the global formula does not require differentiating
the integer index. Near a translated lower seam a fixed number of lower
steps is applied to the patched chart. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Fixed
open Fixed.Gluing (period down up)
open scoped Real

variable {u : Cb} {L c : ℝ} {n : ℕ} {z : ℂ}

theorem extended_lower_deriv (h : Certificate L) (p : Outside L u c)
    (hz : gap u c (shifted n z) ∈ Ico 0 (2*π))
    (hd : DifferentiableAt ℂ ((down L)^[n]) (Φ L u c (shifted n z))) :
    HasDerivAt (extended L u c)
      (deriv ((down L)^[n]) (Φ L u c (shifted n z))*deriv (Φ L u c) (shifted n z)) z := by
  have hb := mem_base.mpr (Ico_subset_Icc_self hz)
  have hp := ((lowerPatch_deriv h p hb).comp z (shifted_deriv n z)).congr_deriv (mul_one _)
  have hs : HasDerivAt ((down L)^[n])
      (deriv ((down L)^[n]) (Φ L u c (shifted n z))) ((lowerPatch L u c ∘ shifted n) z) := by
    rw [Function.comp_apply,lowerPatch_value L hb]
    exact hd.hasDerivAt
  apply (hs.comp z hp).congr_of_eventuallyEq
  have hh : gap u c (shifted n z) ∈ Ioo (-(2*π)) (2*π) :=
    ⟨lt_of_lt_of_le (neg_neg_of_pos Real.two_pi_pos) hz.1,hz.2⟩
  filter_upwards [((gap_cont p).continuousAt.comp (shifted_deriv n z).continuousAt).eventually
    (isOpen_Ioo.eventually_mem hh)] with w hw
  exact lower_local L (n := n) hw

theorem extended_base_deriv (h : Certificate L) (p : Outside L u c) (hz : z ∈ base u c) :
    HasDerivAt (extended L u c) (deriv (Φ L u c) z) z := by
  rcases (mem_base.mp hz).1.eq_or_lt with he|ht
  · have hh : gap u c (shifted 0 z) ∈ Ico 0 (2*π) := by
      rw [shifted_zero,← he]
      exact ⟨le_rfl,Real.two_pi_pos⟩
    simpa only [Function.iterate_zero,deriv_id,one_mul,shifted_zero] using
      extended_lower_deriv h p hh differentiableAt_id
  · apply (upperPatch_deriv h p hz).congr_of_eventuallyEq
    filter_upwards [(gap_cont p).continuousAt.eventually (lt_mem_nhds ht)] with w hw
    exact upper_local L (le_of_lt hw)

theorem extended_upper_deriv (h : Certificate L) (p : Outside L u c)
    (hz : 2*π < gap u c z) (hb : z-period ∈ base u c)
    (hi : |(Φ L u c (z-period)-(θ L : ℂ)*I).im| ≤ 0.73*θ L) :
    HasDerivAt (extended L u c)
      (deriv (up L) (Φ L u c (z-period))*deriv (Φ L u c) (z-period)) z := by
  have hp := (((base_diff h p hb).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const period)))
    |>.congr_deriv (mul_one _)
  have hs := (h.up_analytic hi).differentiableAt.hasDerivAt
  have hh := hs.comp z hp
  apply hh.congr_of_eventuallyEq
  filter_upwards [(gap_cont p).continuousAt.eventually (lt_mem_nhds hz)] with w hw
  exact extended_upper L hw

end TetrationEnergy.Single.Band
