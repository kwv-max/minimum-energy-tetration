import TetrationEnergy.Single.Rate.Estimates.TransferVanish

/-! The two open chart pieces only need to cover the segment between them.
On the second piece the difference of the two Taylor polynomials vanishes
after rescaling on the part of the piece in the overlap tube. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

variable {V₀ V₁ : Set ℂ}

private theorem chart_open (hx : Regular X) (hV : IsOpen V₀) (hsub : V₀ ⊆ disk) :
    IsOpen (X '' V₀) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [← hx.local_map (hsub hz)]
  exact image_mem_map (hV.mem_nhds hz)

private theorem chart_transport {P : ℕ → ℂ → ℂ}
    (hx : Regular X) (hV : IsOpen V₀) (hsub : V₀ ⊆ disk)
    (ht : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*pull (P i) X w) 0 atTop V₀) :
    TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*P i z) 0 atTop (X '' V₀) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  rintro ε hε _ ⟨w,hw,rfl⟩
  let M := ‖deriv X w‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hb : {u | ‖deriv X u‖ < M} ∈ 𝓝 w :=
    (((hx.1.deriv isOpen_ball).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hsub hw))).norm).eventually (gt_mem_nhds (by unfold M; linarith))
  obtain ⟨Z,hZ,he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp ht (ε/M) (div_pos hε hM) w hw
  rw [hV.nhdsWithin_eq hw] at hZ
  refine ⟨X '' (V₀ ∩ Z ∩ {u | ‖deriv X u‖ < M}),mem_nhdsWithin_of_mem_nhds ?_,?_⟩
  · rw [← hx.local_map (hsub hw)]
    exact image_mem_map (inter_mem (inter_mem (hV.mem_nhds hw) hZ) hb)
  filter_upwards [he] with i hi
  rintro _ ⟨u,⟨⟨hu,hzu⟩,hmu⟩,rfl⟩
  have heq : (c i:ℂ)*P i (X u) = ((c i:ℂ)*pull (P i) X u)*deriv X u := by
    rw [pull,mul_assoc,div_mul_cancel₀ _ (hx.2 _ (hsub hu))]
  rw [Pi.zero_apply,dist_zero_left,heq,norm_mul]
  have h₁ := hi u hzu
  rw [Pi.zero_apply,dist_zero_left] at h₁
  exact (mul_le_mul_of_nonneg_left (le_of_lt hmu) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hM).mp h₁)

theorem jets_of_charts (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (h₀ : IsOpen V₀) (h₀' : V₀ ⊆ disk) (h₁ : IsOpen V₁) (h₁' : V₁ ⊆ disk)
    (hm : ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ X '' V₀ ∪ image L X '' V₁)
    (hφ : Tendsto φ atTop atTop) (hc : ∀ i, 0 < c i) (ht : TailBound κ v c)
    (ha : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*first X S (v i) w) 0 atTop V₀)
    (hb : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*second L X S (v i) w) 0 atTop V₁)
    {f : ℕ → ℝ → ℝ} (hf : ∀ i, EqOn (f i) (v i).raw.value (Icc 0 1)) (j : ℕ) :
    TendstoUniformlyOn (fun i x => c i * (iteratedDerivWithin j (f i) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  have hd := h.inside.diskTrace hL
  have hx : Regular X := ⟨hd.1,hd.2.2.1⟩
  have hy := hx.exp_image hL
  have ha' := chart_transport (P := fun i z => (v i).A z - H z) (c := c) hx h₀ h₀'
    (ha.congr (fun i w hw => by
      simp only [first,Pi.sub_apply,hs.left (h₀' hw),pull,sub_div]))
  have hb' := chart_transport (P := fun i z => (v i).B z - H z) (c := c) hy h₁ h₁'
    (hb.congr (fun i w hw => by
      simp only [second,Pi.sub_apply,hs.right (h₁' hw),pull,sub_div]))
  have he := rem_plane_limit h.radius hφ hc ht
  have hf' : TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).A z - H z)) 0
      atTop (image L X '' V₁ ∩ tube κ) := by
    have hl := (hb'.mono (inter_subset_left (t := tube κ))).sub
      (he.mono (inter_subset_right (s := image L X '' V₁)))
    rw [sub_zero] at hl
    exact hl.congr (fun i z _ => by simp only [Pi.sub_apply]; ring)
  have hr₀ := chart_open hx h₀ h₀'
  have hr₁ := (chart_open hy h₁ h₁').inter (tube_open κ)
  apply jets_of_plane h.radius hs hr (hr₀.union hr₁)
    (union_subset_union (image_mono h₀') (inter_subset_left.trans (image_mono h₁')))
    _ hφ hc ht (ha'.union hr₀ hr₁ hf') hf j
  intro x hx'
  rcases hm x hx' with hz|hz
  · exact Or.inl hz
  exact Or.inr ⟨hz,segment_in_tube h.radius hx'⟩

end TetrationEnergy.Single.Rate

