import TetrationEnergy.Single.Rate.Reference.CollarGlue

/-! A uniform extra width follows from analyticity on the closed strip
and a fixed positive extra width outside a bounded rectangle. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology Metric Strip
open scoped Real ComplexConjugate

def box (R a b : ℝ) : Set ℂ := {z | |z.re| ≤ R ∧ z.im ∈ Icc a b}

theorem box_compact (R a b : ℝ) : IsCompact (box R a b) := by
  have hc : IsClosed (box R a b) :=
    (isClosed_le continuous_re.abs continuous_const).inter (isClosed_Icc.preimage continuous_im)
  apply (isCompact_closedBall (0:ℂ) (R+|a|+|b|)).of_isClosed_subset hc
  intro z hz
  rw [mem_closedBall_zero_iff]
  apply (norm_le_abs_re_add_abs_im z).trans
  rcases abs_choice z.im with h|h <;> rw [h] <;>
    linarith only [hz.1,hz.2.1,hz.2.2,neg_le_abs a,le_abs_self b,abs_nonneg a,abs_nonneg b]

variable {r R ε : ℝ} {V U F : ℂ → ℂ} {z : ℂ}

theorem near_box (hε : 0 < ε) (hx : |z.re| ≤ R)
    (hy : z.im ∈ Icc (-ε) (π+ε)) : z ∈ cthickening ε (box R 0 π) := by
  have he : ∃ y ∈ Icc (0:ℝ) π, |z.im-y| ≤ ε := by
    rcases lt_or_ge z.im 0 with hl|hl
    · exact ⟨0,left_mem_Icc.mpr Real.pi_pos.le,abs_le.mpr
        ⟨by linarith only [hy.1],by linarith only [hl,hε]⟩⟩
    rcases lt_or_ge π z.im with hu|hu
    · exact ⟨π,right_mem_Icc.mpr Real.pi_pos.le,abs_le.mpr
        ⟨by linarith only [hu,hε],by linarith only [hy.2]⟩⟩
    exact ⟨z.im,⟨hl,hu⟩,by simpa only [sub_self,abs_zero] using hε.le⟩
  obtain ⟨y,hm,hd⟩ := he
  let w := z - ((z.im-y:ℝ):ℂ)*I
  have hw : w ∈ box R 0 π := by
    simp only [box,w,mem_setOf_eq,sub_re,sub_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,
      neg_zero,sub_zero,sub_sub_cancel]
    exact ⟨hx,hm⟩
  apply mem_cthickening_of_dist_le z w ε _ hw
  simpa only [dist_eq_norm,w,sub_sub_cancel,norm_mul,norm_real,norm_I,mul_one,
    Real.norm_eq_abs] using hd

theorem width (ha : AnalyticOnNhd ℂ V closedStrip)
    (hf : ∀ z : ℂ, R < |z.re| → z.im ∈ Icc (-1) (π+1) → AnalyticAt ℂ V z) :
    ∃ ε : ℝ, ε ∈ Ioc 0 1 ∧ AnalyticOnNhd ℂ V (collar (-ε) (π+ε)) := by
  obtain ⟨δ,hδ,hs⟩ := (box_compact R 0 π).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ V) (fun z hz => ha z hz.2)
  let ε := min δ 1
  have hε : ε ∈ Ioc (0:ℝ) 1 := ⟨lt_min hδ zero_lt_one,min_le_right _ _⟩
  refine ⟨ε,hε,fun z hz => ?_⟩
  rcases le_or_gt |z.re| R with hx|hx
  · have hd : ε ≤ δ := min_le_left _ _
    exact hs (near_box hδ hx ⟨by linarith only [hz.1,hd],by linarith only [hz.2,hd]⟩)
  exact hf z hx ⟨by linarith only [hz.1,hε.2],by linarith only [hz.2,hε.2]⟩

theorem folded_left (hr : r < 0) (hx : z.re < r) :
    fold (patch r U F) =ᶠ[𝓝 z] U := by
  filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hx)] with w hw
  rw [fold,if_pos (le_of_lt (lt_trans hw hr)),patch,if_pos hw]

theorem folded_far (hr : r < 0) (hr' : r < R)
    (hu : AnalyticOnNhd ℂ U {w : ℂ | w.im ∈ Icc (-1) (π+1) ∧ w.re < R})
    (hx : -r < |z.re|) (hy : z.im ∈ Icc (-1) (π+1)) :
    AnalyticAt ℂ (fold (patch r U F)) z := by
  have hl {q : ℂ} (hq : q.re < r) (hw : q.im ∈ Icc (-1) (π+1)) :
      AnalyticAt ℂ (fold (patch r U F)) q :=
    (hu q ⟨hw,hq.trans hr'⟩).congr (folded_left hr hq).symm
  rcases lt_or_ge z.re 0 with ht|ht
  · rw [abs_of_neg ht] at hx
    exact hl (neg_lt_neg_iff.mp hx) hy
  rw [abs_of_nonneg ht] at hx
  have he := reflected_analytic (hl
    (show (-conj z).re < r by rw [neg_re,conj_re]; linarith only [hx])
    (by simpa only [neg_im,conj_im,neg_neg] using hy))
  apply he.congr
  filter_upwards [continuous_re.continuousAt.eventually_ne
    (show z.re ≠ 0 by linarith only [hx,hr])] with w hw
  rw [reflected,fold_reflect _ hw,starRingEnd_self_apply]

end TetrationEnergy.Single.Rate.Collar
