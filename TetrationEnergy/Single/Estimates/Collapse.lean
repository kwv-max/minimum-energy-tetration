import TetrationEnergy.Single.Estimates.Quotient
import TetrationEnergy.Single.Fourier.FourierTail

/-! Passage from sequential exclusion of concentration to a uniform estimate.
In this step there is no Abel function, known limit or uniqueness theorem. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric MeasureTheory
variable {L T κ : ℝ} {X H : ℂ → ℂ}

theorem field_zero (h : field L X H) (hx : Regular X) (hx0 : X 0 = 0)
    (hs : ∀ x ∈ Icc (0:ℝ) 1, H x = 0) : EqOn H 0 (region L X) := by
  have ha : AnalyticOnNhd ℂ H (X '' disk) :=
    (h.1.mono subset_union_left).analyticOnNhd hx.open_image
  have hz : (0:ℂ) ∈ X '' disk := ⟨0,mem_ball_self zero_lt_one,hx0⟩
  have hp : IsPreconnected (X '' disk) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image X hx.1.continuousOn
  have hf : ∃ᶠ z in 𝓝[≠] (0:ℂ), H z = 0 := by
    have ht : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using Complex.continuous_ofReal.continuousWithinAt
          (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with x hx'
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx')
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with x h1 h2
    exact hs x ⟨(show 0 < x from h1).le,h2.le⟩
  have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hp hz hf
  intro x hx'
  rcases hx' with h'|⟨w,hw,rfl⟩
  · exact he h'
  · rw [image,h.2 _ (mem_image_of_mem _ hw),he (mem_image_of_mem _ hw)]
    simp

def VanishInside (L κ : ℝ) (X : ℂ → ℂ) {φ : ℕ → ℕ}
    (d : ∀ i, Data (φ i)) (c : ℕ → ℝ) : Prop :=
  TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(d i).A z)
    0 atTop (X '' disk ∪ (image L X '' disk ∩ tube κ)) ∧
  TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(d i).B z)
    0 atTop (image L X '' disk ∪ (X '' disk ∩ tube κ))

theorem extract_vanishing (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (d : ∀ i, Data (φ i)) (hg : ∀ i, (d i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i)
    (hn : ∀ i, c i * traceGauge L T X (φ i) (d i) = 1)
    (hz : Tendsto (fun i => c i * cost κ (d i)) atTop (𝓝 0))
    (hs : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun i => c i * (d i).left x) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      VanishInside L κ X (φ := φ ∘ ψ) (fun i => d (ψ i)) (c ∘ ψ) := by
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  obtain ⟨ψ,F,hψ,_,ha,hb',_⟩ :=
    montel_trace_subseq hL ht φ hφ d hg c hp 1 (Eventually.of_forall fun i => (hn i).le)
  have hb : ∀ᶠ j in atTop, c (ψ j) * cost κ (d (ψ j)) ≤ 1 :=
    ((hz.comp hψ.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one)).mono fun _ hi => hi.le
  obtain ⟨H,he,_,_,ht',ht''⟩ :=
    plane_field hk hL hx ho (hφ.comp hψ.tendsto_atTop) (d := fun j => d (ψ j))
      (c := fun j => c (ψ j)) (fun j => hp (ψ j)) hb ha hb'
  obtain ⟨hr,hc⟩ := segment_limit hk hu (fun j => d (ψ j)) (fun j => c (ψ j)) ht'
  have h0 := field_zero he hx ht.2.1 (by
    intro x hx'
    have hh : (H x).re = 0 := tendsto_nhds_unique (hc.tendsto_at hx')
      ((hs x hx').comp hψ.tendsto_atTop)
    rw [← hr x hx',hh,Complex.ofReal_zero])
  refine ⟨ψ,hψ,ht'.congr_right (h0.mono ?_),ht''.congr_right (h0.mono ?_)⟩
  · exact union_subset_union_right _ inter_subset_left
  · rintro z (h|h)
    · exact Or.inr h
    · exact Or.inl h.1

/-- A normalized sequence with small data cannot vanish in both interiors. -/
def NoEscape (L κ T : ℝ) (X : ℂ → ℂ) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
  ∀ (d : ∀ i, Data (φ i)), (∀ i, (d i).Glued L) →
  ∀ (c : ℕ → ℝ), (∀ i, 0 < c i) →
    (∀ i, c i * traceGauge L T X (φ i) (d i) = 1) →
    Tendsto (fun i => c i * cost κ (d i)) atTop (𝓝 0) →
    VanishInside L κ X d c → False

theorem with_interval_of_escape (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (he : NoEscape L κ T X) : WithInterval L κ (traceGauge L T X) := by
  by_contra hf
  simp only [WithInterval,eventually_atTop] at hf
  push Not at hf
  let N := traceGauge L T X
  have bad (i : ℕ) : ∃ n ≥ i, ∃ d : Data n, d.Glued L ∧ ∃ M : ℝ,
      (∀ x ∈ Icc (0:ℝ) 1, |d.left x| ≤ M) ∧
      ((i:ℝ)+1)*(cost κ d + M) < N n d := hf (i+1) (by positivity) i
  choose φ hφ d hg M hM hbad using bad
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have pos (i : ℕ) : 0 < cost κ (d i) := zero_lt_one.trans_le (cost_ge_one hk _)
  have hm (i : ℕ) : 0 ≤ M i := (abs_nonneg _).trans (hM i 0 (left_mem_Icc.mpr zero_le_one))
  have hn (i : ℕ) : 0 < N (φ i) (d i) :=
    lt_trans (mul_pos (by positivity) (add_pos_of_pos_of_nonneg (pos i) (hm i))) (hbad i)
  let c := fun i => (N (φ i) (d i))⁻¹
  have hp (i) : 0 < c i := inv_pos.mpr (hn i)
  have hc1 (i) : c i * N (φ i) (d i) = 1 := inv_mul_cancel₀ (hn i).ne'
  have bound (i : ℕ) : c i * (cost κ (d i)+M i) ≤ 1/((i:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = c i * (((i:ℝ)+1)*(cost κ (d i)+M i)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hbad i).le (hp i).le).trans_eq (hc1 i)
  have hz : Tendsto (fun i => c i * cost κ (d i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (mul_pos (hp i) (pos i)).le)
      (fun i => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hm i)) (hp i).le).trans
        (bound i))
  have hs (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      Tendsto (fun i => c i * (d i).left x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => abs_nonneg _)
    intro i
    dsimp only
    rw [abs_mul,abs_of_pos (hp i)]
    exact (mul_le_mul_of_nonneg_left ((hM i x hx).trans
      (le_add_of_nonneg_left (pos i).le)) (hp i).le).trans (bound i)
  obtain ⟨ψ,hψ,hv⟩ := extract_vanishing hL hk ht hu ho hφ' d hg c hp hc1 hz hs
  exact he (φ ∘ ψ) (hφ'.comp hψ.tendsto_atTop) (fun i => d (ψ i)) (fun i => hg (ψ i))
    (c ∘ ψ) (fun i => hp (ψ i)) (fun i => hc1 (ψ i)) (hz.comp hψ.tendsto_atTop) hv

/-- The local Fourier shift error is required only along a normalized
sequence escaping on compact subsets. For the remaining half-line the
analytic multiplier gives a fixed small multiple of the total mass. -/
theorem impossible_traces {m u δ : ℝ} (hm : 0 < m)
    (hu : 0.295 ≤ u) (hU : u ≤ 0.52) (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68)
    (F G : ℕ → ℂ → ℂ)
    (hF : ∀ i, Strip.Regular (F i)) (hG : ∀ i, Strip.Regular (G i))
    (rF : ∀ i, Strip.Reflects (F i)) (rG : ∀ i, Strip.Reflects (G i))
    (mass : ∀ i, (∫ x, Strip.physicalSize (F i) (G i) x) = 2 * m)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ x, Strip.physicalForm (F i) (G i) x) ≤ ε)
    (ht : Tendsto (fun i => ∫ x in Iic (14:ℝ),
      Strip.physicalError u δ (Strip.damp (F i)) (Strip.damp (G i)) x) atTop (𝓝 0)) :
    False := by
  let S := m/(4*(m+144408))
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨i,hi,hk⟩ := ((small (2*1*1*S) (by positivity)).and
    (ht.eventually (gt_mem_nhds (show 0 < m / 288016 by positivity)))).exists
  have hh : ModeBounds u δ m 1 1 S 0 :=
    Strip.modeBounds_of_cutoff (hF i) (hG i) (rF i) (rG i)
      (by linarith) hU ⟨by linarith,by linarith [Real.pi_gt_three]⟩
      (by simpa using mass i) hi (hk.le.trans (by simp; positivity))
  have h := absorb_modes hu hU hd hD hm zero_lt_one hS le_rfl hh
  have ha : (1 + 144408 * 1 / m) * (S + 0) = 1/4 := by
    unfold S
    field_simp
    ring
  linarith


end TetrationEnergy.Single
