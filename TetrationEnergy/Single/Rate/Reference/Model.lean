import TetrationEnergy.Single.Rate.Basic

/-! Extract a normalized limit field from the comparison polynomials. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open scoped ComplexConjugate
variable {L κ T d u δ : ℝ} {X H F U W : ℂ → ℂ} {D : ℝ → ℝ}

structure Reference (L T : ℝ) (X H F : ℂ → ℂ) : Prop where
  physical : field L X H
  normalized : H 0 = 1
  analytic : AnalyticOnNhd ℂ F disk
  growth : ∃ C : ℝ, 0 < C ∧ DiskGrowth T C F
  symmetry : ∀ z ∈ disk, F (conj z) = conj (F z)
  left : ∀ w ∈ disk, H (X w) = F w * deriv X w
  right : ∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w

theorem reference_exists (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68) :
    ∃ H F, Reference L T X H F ∧ ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x) := by
  have hk := h.radius
  have he : δ ∈ Ioo 0 π := ⟨by linarith [hD.1],by linarith [hD.2,Real.pi_gt_three]⟩
  have hr := Strip.ShiftGeometry.of_overlap h.inside hL he h.bottom h.top h.margin h.common
  have hn := no_escape_of_charts hL h.radius h.inside h.outside h.contour h.symmetry hr hU hD
  have ht := h.inside.diskTrace hL
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  have ho := subset_closure.trans h.margin
  have hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0 := fun _ hz => h.quotient.real_ne h.segment h.speed hz
  have hc := compact_of_cover hL hk ht h.segment ho h.quotient h.speed
  obtain ⟨B,hB,hb⟩ := stability hk hd hc (with_interval_of_escape hL hk ht h.segment ho hn)
  let v := fun i => polyData i L
  have hg (i) : (v i).Glued L := (glued_iff hL _).mpr (poly_fits i hL)
  have hm : ∀ᶠ i in atTop, (1:ℝ)*traceGauge L T X i (v i) ≤ B := by
    filter_upwards [hb] with i hi
    simpa [v,cost,polyData] using hi _ (hg i)
  obtain ⟨ψ,F,hψ,hf,ha,hb',hg'⟩ := montel_trace_subseq hL ht id tendsto_id v hg
    (fun _ => 1) (fun _ => zero_lt_one) B hm
  have hl : ∀ᶠ j in atTop, (1:ℝ) * cost κ (v (ψ j)) ≤ 1 := by
    simp [v,cost,polyData]
  obtain ⟨H,hf',h₁,h₂,hu,_⟩ :=
    plane_field hk hL hx ho hψ.tendsto_atTop (d := fun j => v (ψ j))
      (c := fun _ => 1) (fun _ => zero_lt_one) hl ha hb'
  obtain ⟨hr,ht'⟩ := segment_limit hk h.segment (fun j => v (ψ j)) (fun _ => 1) hu
  have hzero : H 0 = 1 := by
    have ht₀ := ht'.tendsto_at (left_mem_Icc.mpr zero_le_one)
    have hz : (H 0).re = 1 := by simpa [Data.left,eq_comm] using ht₀
    simpa [hz,eq_comm] using hr 0 (left_mem_Icc.mpr zero_le_one)
  refine ⟨H,F,⟨hf',hzero,hf.analyticOnNhd Metric.isOpen_ball,⟨B,hB,hg'⟩,?_,h₁,h₂⟩,?_⟩
  · intro z hz
    have hz' : conj z ∈ disk := by simpa [disk,mem_ball_zero_iff] using hz
    have he := (Strip.leftChart h.inside).deriv_conj h.symmetry z (ball_subset_away _ hz)
    have ht := (Complex.continuous_conj.continuousAt.tendsto.comp (ha.tendsto_at hz))
    apply tendsto_nhds_unique (ha.tendsto_at hz')
    simpa [Function.comp_def,pull,h.symmetry _ hz,he,Data.A] using ht
  · intro x hx'
    have hq := h.quotient.lift hL hx h.segment h.speed hf' hg' h₁ h₂ hr
    rw [← hr x hx',lift_identify hd hq hx',Complex.ofReal_zero,hzero,Complex.one_re,mul_one]

end TetrationEnergy.Single.Rate
