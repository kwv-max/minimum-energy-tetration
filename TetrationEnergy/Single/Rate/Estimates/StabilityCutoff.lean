import TetrationEnergy.Single.Rate.Estimates.StabilityLeft
import TetrationEnergy.Single.Rate.Estimates.Compact

/-! The two orientations of the matching estimate give the cutoff used
by the four-mode inequality. Only a scaled remainder bound on smaller
tubes is used, so the normalization factors need not stay bounded. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Strip

variable {L κ T d u δ : ℝ} {X H S : ℂ → ℂ}

private theorem bottom_defect (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) :
    defect (delta u δ) G F (delta x 0) = leftError u δ (damp F) (damp G) x := by
  simp [defect, leftError, delta]

private theorem top_defect (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) :
    defect (-delta u δ) F G (delta x π) = rightError u δ (damp F) (damp G) x := by
  simp only [defect, rightError, trace, delta, neg_neg, sub_eq_add_neg]

theorem error_cutoff (h : ShiftGeometry L κ T u δ X) (hx : DiskGeometry T d X)
    (hL : 0 < L) (hκ : 1 < κ) (hδ : δ ∈ Ioo 0 π) (hs : Profile L T d X H S)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ∀ i, Data (φ i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hn : ∀ i, c i * gauge L T X S (φ i) (v i) ≤ 1)
    (ht : TailBound κ v c) (hv : VanishDifferences L κ X H v c) (b : ℝ) :
    Tendsto (fun i => ∫ x in Iic b, physicalError u δ
      (damp (scaledField (c i) (first X S (v i)) ∘ chi T))
      (damp (scaledField (c i) (second L X S (v i)) ∘ chi T)) x) atTop (𝓝 0) := by
  let P := fun i => scaledField (c i) ((v i).A - H)
  let Q := fun i => scaledField (c i) ((v i).B - H)
  let F := fun i => scaledField (c i) (first X S (v i))
  let G := fun i => scaledField (c i) (second L X S (v i))
  have hrem : TendstoLocallyUniformlyOn (Q - P) 0 atTop (tube κ) := by
    apply (rem_plane_limit hκ hφ hc ht).congr
    intro i z _
    simp only [Q, P, Pi.sub_apply, scaledField, mul_sub, sub_sub_sub_cancel_right]
  have hrev : TendstoLocallyUniformlyOn (P - Q) 0 atTop (tube κ) := by
    simpa only [neg_sub, neg_zero] using hrem.neg
  have hp (i : ℕ) : PullOn T X (image L X) (P i) (F i) ∧
      PullOn T (image L X) X (Q i) (G i) := profile_pulls hx hL hs (v i) (c i)
  have hr (i : ℕ) := residual_regular hx hL hs (v i) (c i)
  have hg (i : ℕ) : DiskGrowth T 1 (F i) ∧ DiskGrowth T 1 (G i) := by
    obtain ⟨h₁, h₂⟩ := fields_growth hx hL hs (v i)
    have hN : 0 ≤ gauge L T X S (φ i) (v i) := Real.sqrt_nonneg _
    exact ⟨h₁.scale (hc i).le hN (hn i), h₂.scale (hc i).le hN (hn i)⟩
  have h₁ := matched_integral h.bottom (rightChart hx hL) (leftChart hx)
    (left_mem_Icc.mpr pi_pos.le) (by simpa using hδ)
    (fun i => (hp i).2) (fun i => (hp i).1) hrem (fun i => (hg i).1)
    (fun i => (hr i).2) (fun i => (hr i).1)
    (hv.2.mono subset_union_right) (hv.1.mono subset_union_left) b
  have h₂ := matched_integral h.top (leftChart hx) (rightChart hx hL)
    (right_mem_Icc.mpr pi_pos.le)
    (by rw [Complex.neg_im, delta_im]; exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
    (fun i => (hp i).1) (fun i => (hp i).2) hrev (fun i => (hg i).2)
    (fun i => (hr i).1) (fun i => (hr i).2)
    (hv.1.mono subset_union_right) (hv.2.mono subset_union_left) b
  simp_rw [bottom_defect] at h₁
  simp_rw [top_defect] at h₂
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun i => ?_)
  have hd : δ ∈ Icc 0 π := ⟨hδ.1.le, hδ.2.le⟩
  exact (integral_add
    (leftError_inL12 (hr i).1.damp (hr i).2.damp hd u).normSq.physical.integrableOn
    (rightError_inL12 (hr i).1.damp (hr i).2.damp hd u).normSq.physical.integrableOn).symm

end TetrationEnergy.Single.Rate
