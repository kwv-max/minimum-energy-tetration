import TetrationEnergy.Single.Fixed.Branch.FixedGSlope
import Mathlib.Analysis.Complex.RealDeriv

/-! Horizontal monotonicity for the imaginary part of log-sinc on the
lower half-disk. This lets us compare the imaginary part of G to its
values on the imaginary axis, with no rectangular partition. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Gluing
open Complex Set
open scoped ComplexConjugate

theorem along_im {f : ℂ → ℂ} {t : ℝ} {a b d : ℂ}
    (hd : HasDerivAt f d (a + (t : ℂ)*b)) :
    HasDerivAt (fun s : ℝ => (f (a+(s : ℂ)*b)).im) (d*b).im t := by
  have he := ((hd.comp (t : ℂ)
    (((hasDerivAt_id' (t : ℂ)).mul_const b).const_add a)).mul_const (-I)).real_of_complex
  simpa only [Function.comp_apply,one_mul,mul_re,neg_re,I_re,I_im,
    mul_zero,mul_neg,mul_one,zero_sub,neg_neg] using he

theorem along_real {f : ℂ → ℂ} {t : ℝ} {a d : ℂ}
    (hd : HasDerivAt f d ((t : ℂ)+a)) :
    HasDerivAt (fun s : ℝ => (f ((s : ℂ)+a)).im) d.im t := by
  have he := ((hd.comp (t : ℂ)
    ((hasDerivAt_id' (t : ℂ)).add_const a)).mul_const (-I)).real_of_complex
  simpa only [Function.comp_apply,mul_one,mul_re,neg_re,I_re,I_im,
    mul_zero,mul_neg,zero_sub,neg_neg] using he

private theorem sinh_le {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  let f := fun x : ℝ => x * Real.cosh x - Real.sinh x
  have hd (x : ℝ) : HasDerivAt f (x*Real.sinh x) x := by
    refine (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).congr_deriv ?_
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) (by
      intro x
      rw [(hd x).deriv]
      rcases le_total 0 x with h|h
      · exact mul_nonneg h (Real.sinh_nonneg_iff.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos h (Real.sinh_nonpos_iff.mpr h))
  simpa [f] using hm ht

private theorem cos_parts (z : ℂ) :
    (cos z).re = Real.cos z.re * Real.cosh z.im ∧
    (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  have he : cos z = (Real.cos z.re : ℂ) * (Real.cosh z.im : ℂ) -
      (Real.sin z.re : ℂ) * ((Real.sinh z.im : ℂ) * I) := by
    rw [ofReal_sin,ofReal_cosh,ofReal_cos,ofReal_sinh,← cos_mul_I,← sin_mul_I,
      ← cos_add,re_add_im]
  rw [he]
  simp only [sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    add_zero,sub_zero,mul_one,zero_sub,and_self]

private theorem sinh_comparison (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t*(Real.sin x^2 + Real.sinh t^2) ≤ Real.sinh t * Real.cosh t * (x^2 + t^2) := by
  have hs := Real.self_le_sinh_iff.mpr ht
  have hn := Real.sinh_nonneg_iff.mpr ht
  have ha : t ≤ Real.sinh t * Real.cosh t :=
    hs.trans (le_mul_of_one_le_right hn (Real.one_le_cosh _))
  have hb := mul_le_mul_of_nonneg_left (sinh_le ht) (mul_nonneg ht hn)
  linarith only [hb,mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x := x)) ht,
    mul_le_mul_of_nonneg_right ha (sq_nonneg x)]

theorem H_deriv_im {z : ℂ} (hi : z.im < 0) (hz : ‖z‖ ≤ 2.1) :
    0 ≤ (deriv H z).im := by
  have hn : z ≠ 0 := fun h => by rw [h,zero_im] at hi;exact lt_irrefl _ hi
  have he : (cos z / sin z).im =
      Real.sinh (-z.im)*Real.cosh (-z.im) / normSq (sin z) := by
    rw [div_im,← sub_div,(cos_parts z).1,(cos_parts z).2,(sin_parts z).1,
      (sin_parts z).2,Real.sinh_neg,Real.cosh_neg]
    congr 1
    linear_combination -Real.sinh z.im * Real.cosh z.im * (Real.sin_sq_add_cos_sq z.re)
  rw [H_deriv_eq hn hz,sub_im,he,one_div,inv_im,sub_nonneg,
    div_le_div_iff₀ (normSq_pos.mpr hn) (normSq_pos.mpr (sine_ne hn hz)),
    normSq_eq_norm_sq (sin z),sin_norm_sq,normSq_apply z]
  have hh := sinh_comparison z.re (neg_nonneg.mpr hi.le)
  rw [Real.sinh_neg,Real.cosh_neg,neg_sq,neg_sq] at hh
  rw [Real.sinh_neg,Real.cosh_neg]
  linarith only [hh]

theorem H_im_mono {z w : ℂ} (hi : z.im = w.im) (ht : w.im < 0) (hr : z.re ≤ w.re)
    (hz : ‖z‖ ≤ 2.1) (hw : ‖w‖ ≤ 2.1) : (H z).im ≤ (H w).im := by
  let f := fun t : ℝ => (H ((t : ℂ)+w.im*I)).im
  have ha (t : ℝ) (ht' : t ∈ Icc z.re w.re) :
      ‖(t : ℂ)+w.im*I‖ ≤ 2.1 := by
    have hh (p : ℂ) : ‖p‖^2 = p.re^2 + p.im^2 := by linarith only [sq_norm_sub_sq_re p]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [hh]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [hh,hi] at h₁
    rw [hh] at h₂
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
      mul_zero,mul_one,zero_add,add_zero,sub_zero]
    rcases le_total 0 t with hp|hn
    · exact (add_le_add_left (pow_le_pow_left₀ hp ht'.2 2) _).trans h₂
    · have hq := pow_le_pow_left₀ (neg_nonneg.mpr hn) (neg_le_neg ht'.1) 2
      rw [neg_sq,neg_sq] at hq
      linarith only [hq,h₁]
  have hd (t : ℝ) (ht' : t ∈ Icc z.re w.re) : DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    have hti : ((t : ℂ)+w.im*I).im < 0 := by simpa using ht
    have hn : (t : ℂ)+w.im*I ≠ 0 := by
      intro he;rw [he,zero_im] at hti;exact lt_irrefl _ hti
    have he : HasDerivAt f (deriv H ((t : ℂ)+w.im*I)).im t :=
      along_real (H_analytic hn (ha t ht')).differentiableAt.hasDerivAt
    exact ⟨he.differentiableAt,by rw [he.deriv];exact H_deriv_im hti (ha t ht')⟩
  have hm : MonotoneOn f (Icc z.re w.re) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht' => (hd t ht').1.continuousAt.continuousWithinAt)
      (fun t ht' => (hd t (interior_subset ht')).1.differentiableWithinAt)
      (fun t ht' => (hd t (interior_subset ht')).2)
  have he := hm (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  unfold f at he
  rwa [re_add_im w,← hi,re_add_im z] at he

end TetrationEnergy.Single.Fixed.Gluing
