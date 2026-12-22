import TetrationEnergy.Propagation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! 공통 영역의 연결성과 양쪽 바깥 호의 포함 관계. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set Metric Sector

variable {Y L m : ℝ}

private lemma norm_center (z : ℂ) (m : ℝ) :
    ‖z-(m:ℂ)‖^2 = ‖z‖^2 + m^2 - 2*m*z.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im]
  ring

private lemma vertical {z w : ℂ} (hl : 0 ≤ L) (hm : 0 ≤ m) (hπ : L*Y ≤ Real.pi)
    (hz : z ∈ lens Y L m) (hx : w.re = z.re) (hi : |w.im| ≤ |z.im|) :
    w ∈ lens Y L m := by
  have him : |z.im| ≤ Y := by
    simpa using (Complex.abs_im_le_norm (z-(m:ℂ))).trans hz.1.le
  have hcos : Real.cos (L*z.im) ≤ Real.cos (L*w.im) := by
    rw [← Real.cos_abs,← Real.cos_abs (L*w.im),abs_mul,abs_mul,abs_of_nonneg hl]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      ((mul_le_mul_of_nonneg_left him hl).trans hπ) (mul_le_mul_of_nonneg_left hi hl)
  constructor
  · apply lt_of_le_of_lt _ hz.1
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
      Complex.sub_im,Complex.ofReal_im,sub_zero,hx]
    exact add_le_add le_rfl (by simpa only [sq] using sq_le_sq.mpr hi)
  · apply lt_of_le_of_lt _ hz.2
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [norm_center,expMap,Complex.norm_exp,Complex.exp_re,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,hx]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) (by positivity)) _

private lemma real_lens (x : ℝ) :
    (x:ℂ) ∈ lens Y L m ↔ |x-m| < Y ∧ |Real.exp (L*x)-m| < Y := by
  simp only [lens,mem_setOf_eq,expMap,← Complex.ofReal_mul,← Complex.ofReal_exp,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

private lemma between {x y t : ℝ} (hl : 0 ≤ L) (hx : (x:ℂ) ∈ lens Y L m)
    (hy : (y:ℂ) ∈ lens Y L m) (ht : x ≤ t ∧ t ≤ y) : (t:ℂ) ∈ lens Y L m := by
  simp only [real_lens,abs_lt] at hx hy ⊢
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hl)
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hl)
  exact ⟨⟨by linarith [hx.1.1],by linarith [hy.1.2]⟩,
    ⟨by linarith [hx.2.1],by linarith [hy.2.2]⟩⟩

theorem lens_connected (hl : 0 ≤ L) (hm : 0 ≤ m) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) : IsPreconnected (lens Y L m) := by
  apply isPreconnected_of_forall 0
  intro z hz
  let p := fun t : ℝ => (z.re:ℂ) + ↑t * Complex.I
  have vp : ∀ t ∈ uIcc 0 z.im, p t ∈ lens Y L m := by
    intro t ht
    apply vertical hl hm hπ hz
    · simp [p]
    simp only [p,Complex.add_im,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,zero_add]
    rcases mem_uIcc.mp ht with h | h
    · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]; exact h.2
    · rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2)]; exact neg_le_neg h.1
  have hv : (z.re:ℂ) ∈ lens Y L m := by simpa [p] using vp 0 left_mem_uIcc
  have hr : (0:ℝ) ∈ (fun x : ℝ => (x:ℂ)) ⁻¹' lens Y L m := by simpa using h0
  refine ⟨Complex.ofReal '' uIcc 0 z.re ∪ p '' uIcc 0 z.im, union_subset ?_ ?_,
    Or.inl ⟨0,left_mem_uIcc,Complex.ofReal_zero⟩,
    Or.inr ⟨z.im,right_mem_uIcc,Complex.re_add_im z⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    rcases mem_uIcc.mp ht with h | h
    · exact between hl hr hv h
    · exact between hl hv hr h
  · rintro _ ⟨t,ht,rfl⟩
    exact vp t ht
  · exact IsPreconnected.union (z.re:ℂ) ⟨_,right_mem_uIcc,rfl⟩
      ⟨0,left_mem_uIcc,by simp [p]⟩
      (isPreconnected_uIcc.image _ Complex.continuous_ofReal.continuousOn)
      (isPreconnected_uIcc.image _ (by unfold p; fun_prop))

def rim (P : ℂ) (L s : ℝ) : Set ℂ :=
  wedge P ((L:ℂ)*P) s ∩ sphere P |s|

theorem rim_compact (P : ℂ) (L s : ℝ) : IsCompact (rim P L s) :=
  (isCompact_sphere P |s|).inter_left (closed_wedge _ _ _)

theorem rim_inside {P : ℂ} {s : ℝ} (hr : Radius L P (2*s))
    (hc : P.re = m) (hh : |P.im| = Y) : rim P L s ⊆ lens Y L m := by
  rintro z ⟨hw,he⟩
  have hs : 0 < |s| := abs_pos.mpr (by intro h; have := hr.inward; simp [h] at this)
  have h : ‖z-P‖ = |s| := by simpa [mem_sphere,dist_eq_norm] using he
  have ht : ‖z-P‖ < |2*s| := by rw [h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hw' : z ∈ wedge P ((L:ℂ)*P) (2*s) :=
    ⟨ht.le,hw.2.1,by linarith [hw.2.2]⟩
  have ha := strict_overlap hr hw' (h.symm ▸ hs) ht
  rw [hh,hc] at ha
  exact ha

end TetrationEnergy.Jets
