import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Field.Periodic

/-!
# Periodic entire functions with a reciprocal bound off a graph

A single period can be centered on the seam. On the boundary of a
rectangle around a point on the seam, two linear factors remove the
possible growth where its vertical sides meet the seam. The maximum
modulus principle then controls the whole period uniformly.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex
open scoped Real

variable {b : ℝ → ℝ} {g : ℂ → ℂ} {C : ℝ}

namespace GraphBound

local notation "τ" => (2 * (π : ℂ) * I)

private theorem shift_re (z : ℂ) : (z + τ).re = z.re := by simp
private theorem shift_im (z : ℂ) : (z + τ).im = z.im + 2 * π := by simp

/-- A period shift gives the same estimate measured from either side of the graph. -/
private theorem signed (hp : ∀ z, g (z + τ) = g z) (hC : 0 < C)
    (h : ∀ z : ℂ, z.im ∈ Ioo (b z.re) (b z.re + 2 * π) →
      ‖g z‖ * min (z.im - b z.re) (b z.re + 2 * π - z.im) ≤ C)
    (z : ℂ) (hz : |z.im - b z.re| ≤ π) : ‖g z‖ * |z.im - b z.re| ≤ C := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hz
  rcases lt_trichotomy z.im (b z.re) with hneg|heq|hpos
  · have hw := h (z + τ) (by
      rw [shift_re, shift_im, mem_Ioo]
      constructor <;> linarith [Real.pi_pos])
    rw [hp, shift_im, shift_re, min_eq_right (by linarith)] at hw
    rwa [abs_of_neg (sub_neg.mpr hneg),
      show -(z.im - b z.re) = b z.re + 2 * π - (z.im + 2 * π) by ring]
  · rw [heq,sub_self,abs_zero,mul_zero]
    exact hC.le
  · have hw := h z ⟨hpos,by linarith [Real.pi_pos]⟩
    rw [min_eq_left (by linarith)] at hw
    rwa [abs_of_pos (sub_pos.mpr hpos)]

private def sample (b : ℝ → ℝ) (x : ℝ) : ℂ := ⟨x,b x⟩

private theorem sample_dist (w : ℂ) (b : ℝ → ℝ) (y : ℝ) :
    ‖w - sample b y‖ ≤ |w.re - y| + |w.im - b y| :=
  norm_le_abs_re_add_abs_im _

private theorem vertical {w : ℂ} {y : ℝ} (hy : w.re = y) :
    ‖w - sample b y‖ ≤ |w.im - b w.re| := by
  subst y
  simpa using sample_dist w b w.re

private theorem change (hb : ∀ x y, |b x - b y| ≤ |x - y|) {x y : ℝ}
    (hy : y ∈ Icc (x - 1/4) (x + 1/4)) : |b y - b x| ≤ 1/4 :=
  (hb _ _).trans (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)

private theorem side_dist (hb : ∀ x y, |b x - b y| ≤ |x - y|) {x y : ℝ} {w : ℂ}
    (hy : y ∈ Icc (x - 1/4) (x + 1/4)) (hr : w.re ∈ Icc (x - 1/4) (x + 1/4))
    (hi : w.im ∈ Icc (b x - 1) (b x + 1)) : ‖w - sample b y‖ ≤ 2 := by
  have hs := abs_le.mp (change hb hy)
  have hr' : |w.re - y| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [hr.1,hy.2],by linarith [hr.2,hy.1]⟩
  have hi' : |w.im - b y| ≤ 5/4 :=
    abs_le.mpr ⟨by linarith [hi.1,hs.2],by linarith [hi.2,hs.1]⟩
  exact (sample_dist w b y).trans (by linarith)

private def rect (b : ℝ → ℝ) (x : ℝ) : Set ℂ :=
  Ioo (x - 1/4) (x + 1/4) ×ℂ Ioo (b x - 1) (b x + 1)

/-- Two factors control the possible growth at the two crossings. -/
private theorem boundary (hb : ∀ x y, |b x - b y| ≤ |x - y|) {x : ℝ} {w : ℂ}
    (hw : w ∈ frontier (rect b x)) :
    |w.im - b w.re| ≤ π ∧
      ‖w - sample b (x - 1/4)‖ * ‖w - sample b (x + 1/4)‖ ≤ 8 * |w.im - b w.re| := by
  have h₁ : x - 1/4 < x + 1/4 := by linarith
  have h₂ : b x - 1 < b x + 1 := by linarith
  have hc := frontier_subset_closure hw
  rw [rect,closure_reProdIm,closure_Ioo h₁.ne,closure_Ioo h₂.ne,mem_reProdIm] at hc
  have hs := abs_le.mp (change hb hc.1)
  refine ⟨abs_le.mpr ⟨by linarith [hc.2.1,hs.2,Real.pi_gt_three],
    by linarith [hc.2.2,hs.1,Real.pi_gt_three]⟩,?_⟩
  have hl := side_dist hb (left_mem_Icc.mpr h₁.le) hc.1 hc.2
  have hr := side_dist hb (right_mem_Icc.mpr h₁.le) hc.1 hc.2
  rw [rect,frontier_reProdIm,frontier_Ioo h₁,frontier_Ioo h₂] at hw
  rcases hw with hw|hw
  · have hbot : 1/2 ≤ |w.im - b w.re| := by
      rcases (show w.im = b x - 1 ∨ w.im = b x + 1 from hw.2) with hlo|hhi
      · exact le_trans (by linarith [hs.1]) (neg_le_abs _)
      · exact le_trans (by linarith [hs.2]) (le_abs_self _)
    exact (mul_le_mul hl hr (norm_nonneg _) (by norm_num)).trans (by linarith)
  · rcases (show w.re = x - 1/4 ∨ w.re = x + 1/4 from hw.1) with hlo|hhi
    · exact (mul_le_mul (vertical (b := b) hlo) hr (norm_nonneg _) (abs_nonneg _)).trans
        (by linarith [abs_nonneg (w.im - b w.re)])
    · exact (mul_le_mul hl (vertical (b := b) hhi) (norm_nonneg _) (by norm_num)).trans
        (by linarith [abs_nonneg (w.im - b w.re)])

/-- The centered point is at least a quarter of a unit away from each crossing. -/
private theorem near_seam (hb : ∀ x y, |b x - b y| ≤ |x - y|)
    (hg : Differentiable ℂ g)
    (hs : ∀ w : ℂ, |w.im - b w.re| ≤ π → ‖g w‖ * |w.im - b w.re| ≤ C)
    (z : ℂ) (hz : |z.im - b z.re| ≤ 1/2) : ‖g z‖ ≤ 128 * C := by
  let l := sample b (z.re - 1/4)
  let r := sample b (z.re + 1/4)
  let f := fun w : ℂ => g w * ((w - l) * (w - r))
  have hd : Differentiable ℂ f :=
    hg.mul ((differentiable_id.sub_const l).mul (differentiable_id.sub_const r))
  have hm : ‖f z‖ ≤ 8 * C := by
    have hU : Bornology.IsBounded (rect b z.re) :=
      (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
    apply norm_le_of_forall_mem_frontier_norm_le hU hd.diffContOnCl
    · intro w hw
      obtain ⟨hw₁,hw₂⟩ := boundary hb hw
      rw [show f w = g w * ((w - l) * (w - r)) from rfl,norm_mul,norm_mul]
      calc
        _ ≤ ‖g w‖ * (8 * |w.im - b w.re|) :=
          mul_le_mul_of_nonneg_left hw₂ (norm_nonneg _)
        _ = 8 * (‖g w‖ * |w.im - b w.re|) := by ring
        _ ≤ 8 * C := mul_le_mul_of_nonneg_left (hs w hw₁) (by norm_num)
    · apply subset_closure
      have hzi := abs_le.mp hz
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hzi.1],by linarith [hzi.2]⟩⟩
  have hl : 1/4 ≤ ‖z - l‖ := by
    refine le_trans ?_ (abs_re_le_norm _)
    change 1/4 ≤ |z.re - (z.re - 1/4)|
    exact le_trans (by linarith) (le_abs_self _)
  have hr : 1/4 ≤ ‖z - r‖ := by
    refine le_trans ?_ (abs_re_le_norm _)
    change 1/4 ≤ |z.re - (z.re + 1/4)|
    exact le_trans (by linarith) (neg_le_abs _)
  rw [show f z = g z * ((z - l) * (z - r)) from rfl,norm_mul,norm_mul] at hm
  have hprod := mul_le_mul_of_nonneg_left (mul_le_mul hl hr (by norm_num) (norm_nonneg _))
    (norm_nonneg (g z))
  linarith

private theorem reduce (hp : Function.Periodic g τ) (b : ℝ → ℝ) (z : ℂ) :
    ∃ w : ℂ, g w = g z ∧ |w.im - b w.re| ≤ π := by
  obtain ⟨n,⟨hn₁,hn₂⟩,_⟩ := existsUnique_add_zsmul_mem_Ico
    (by positivity : 0 < 2 * π) z.im (b z.re - π)
  refine ⟨z + n • τ,hp.zsmul n z,?_⟩
  have hr : (z + n • τ).re = z.re := by simp
  have hi : (z + n • τ).im = z.im + n • (2 * π) := by simp
  rw [hr,hi]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end GraphBound

/-- An entire periodic function is uniformly bounded if its growth in one
period is at most reciprocal in the distance in height to a 1-Lipschitz seam. -/
theorem norm_le_of_graph_bound
    (hb : ∀ x y, |b x - b y| ≤ |x - y|) (hg : Differentiable ℂ g)
    (hp : ∀ z : ℂ, g (z + 2 * (π : ℂ) * I) = g z) (hC : 0 < C)
    (h : ∀ z : ℂ, z.im ∈ Ioo (b z.re) (b z.re + 2 * π) →
      ‖g z‖ * min (z.im - b z.re) (b z.re + 2 * π - z.im) ≤ C)
    (z : ℂ) : ‖g z‖ ≤ 128 * C := by
  obtain ⟨w,hw,hz⟩ := GraphBound.reduce hp b z
  rw [← hw]
  have hs := GraphBound.signed hp hC h
  rcases le_total |w.im - b w.re| (1/2) with hnear | hfar
  · exact GraphBound.near_seam hb hg hs w hnear
  · have hu := (mul_le_mul_of_nonneg_left hfar (norm_nonneg (g w))).trans (hs w hz)
    linarith

/-- Liouville's theorem for a periodic entire function with a reciprocal
bound on one open period between the translates of a Lipschitz graph. -/
theorem constant_of_graph_bound
    (hb : ∀ x y, |b x - b y| ≤ |x - y|) (hg : Differentiable ℂ g)
    (hp : ∀ z : ℂ, g (z + 2 * (π : ℂ) * I) = g z) (hC : 0 < C)
    (h : ∀ z : ℂ, z.im ∈ Ioo (b z.re) (b z.re + 2 * π) →
      ‖g z‖ * min (z.im - b z.re) (b z.re + 2 * π - z.im) ≤ C)
    (z : ℂ) : g z = g 0 := by
  refine hg.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨128 * C,?_⟩) _ _
  rintro _ ⟨w,rfl⟩
  exact norm_le_of_graph_bound hb hg hp hC h w

end TetrationEnergy.Single.Orbit
