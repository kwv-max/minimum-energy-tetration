import TetrationEnergy.Single.Band.BandProfiles

/-! Uniform upper boundary at height T, even through arbitrarily many
translations in the two infinite ends. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Warp Fixed
open Fixed.Gluing (period down steps)
open scoped Real

theorem down_ceiling {L x : ℝ} {w : ℂ} {n : ℕ} (h : Certificate L)
    (hx : 8.5 ≤ x) (hw : x/1.41 ≤ |w.re|) (hn : (n : ℝ) ≤ steps x)
    (hs : w.im ≤ 2*π) :
    ((down L)^[n] w).im ≤ 2*π ∧ (n ≠ 0 → ((down L)^[n] w).im < θ L+0.42) := by
  induction n with
  | zero => exact ⟨hs,fun hz => False.elim (hz rfl)⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hn' : (n:ℝ) ≤ steps x := by linarith only [hn]
    let z := (down L)^[n] w
    have hz : z.im ≤ 2*π := (ih hn').1
    have hr : 5.3 < |z.re| := (h.down_iterate hx hw hn').1
    have hb : 3 ≤ |(z-period).re| := by
      rw [sub_re,Gluing.period_re,sub_zero];linarith only [hr]
    have he := (abs_lt.mp ((abs_im_le_norm _).trans_lt (h.G_end_bounds hb).1)).2
    rw [sub_im,sub_im,period_im] at he
    have hg : (down L z).im < θ L + 0.42 := by
      rw [Gluing.down,add_im,mul_I_im,ofReal_re]
      linarith only [he,hz]
    rw [Function.iterate_succ_apply']
    exact ⟨hg.le.trans (by linarith only [h.theta.2,Real.pi_gt_three]),fun _ => hg⟩

namespace Data
variable {L c T A : ℝ} {u : Cb} {z : ℂ} (d : Data L u c T A)
include d

theorem ceiling_row (hz : z.im = T) :
    (extended L u c z).im < θ L + 0.89 ∧ (extended L u c z).im < 1.732*θ L := by
  have hg : gap u c z ≤ T - tau u c 0 := by
    rw [gap,hz];exact sub_le_sub_left (d.tau_lower z.re) T
  rcases le_or_gt 0 (gap u c z) with ht|ht
  · have hb := mem_base.mpr ⟨ht,show gap u c z ≤ 2*π by
      linarith only [hg,d.upper_height,Real.pi_gt_three]⟩
    have hi := (d.basic_im hb).2.1
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.14)] at hi
    rw [extended_base L hb]
    constructor <;> linarith only [hi,hg,d.upper_height,d.above,d.cert.theta.1]
  have hx : 8.5 ≤ |z.re| := by
    by_contra! hh
    rw [gap,hz] at ht
    linarith only [ht,d.tau_core hh.le]
  have hm : z ∈ Maps.slab T := by
    change z.im ∈ Icc _ _
    rw [hz]
    exact Ioo_subset_Icc_self (Orbit.h₀ T)
  have hs := index_mem (ht.trans Real.two_pi_pos)
  have hb := mem_base.mpr (Ico_subset_Icc_self hs)
  have hn := d.lower_count (slab_subset T hm) hs.2
  have hne : index u c z ≠ 0 := by
    intro he
    rw [he,shifted_zero] at hs
    exact ht.not_ge hs.1
  have hi := (down_ceiling d.cert hx (d.lower_entry hb) hn (d.basic_im hb).1.2).2 hne
  rw [extended_lower L hs]
  constructor <;> linarith only [hi,d.cert.theta.1]

theorem ceiling (t : ℝ) : profile (extended L u c) t T < 1.732*θ L :=
  (d.ceiling_row (point_im _ _)).2

end Data
end TetrationEnergy.Single.Band
