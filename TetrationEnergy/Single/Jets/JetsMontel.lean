import TetrationEnergy.Single.Jets.JetsAnalytic

/-! Extracting derivatives along subsequences of the fitted polynomials.
The identified real limit on the segment determines every one-sided jet. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {L κ T : ℝ} {X : ℂ → ℂ} {D : ℝ → ℝ}

theorem left_jets_uniform (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ (traceGauge L T X) D)
    (d : ∀ n, Data n) (hg : ∀ n, (d n).Glued L) (B : ℝ)
    (hb : ∀ᶠ n in atTop, traceGauge L T X n (d n) ≤ B ∧ cost κ (d n) ≤ B)
    (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDeriv j (d n).left)
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) := by
  have hl := left_uniform hd hc d hg B hb
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  let S := X '' disk ∪ (image L X '' disk ∩ tube κ)
  have hs : IsOpen S := hx.open_image.union ((hx.exp_image hL).open_image.inter (tube_open _))
  have hm : MapsTo Complex.ofReal (Icc 0 1) S := by
    intro x h
    rcases hu x h with h'|h'
    · exact Or.inl h'
    exact Or.inr ⟨h',segment_in_tube hk h⟩
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hn
  simp only [eventually_atTop] at hn
  push Not at hn
  choose φ hφ x hx' hbad using hn
  have hp : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨ψ,F,hψ,_,ha,hb',_⟩ := montel_trace_subseq hL ht φ hp (fun i => d (φ i))
    (fun i => hg (φ i)) (fun _ => 1) (fun _ => zero_lt_one) B
    (by simpa using hp.eventually (hb.mono fun _ h => h.1))
  have ht' := hp.comp hψ.tendsto_atTop
  obtain ⟨H,_,_,_,ht'',_⟩ := plane_field hk hL hx ho ht'
    (d := fun i => d (φ (ψ i))) (c := fun _ => 1) (B := B)
    (fun _ => zero_lt_one) (by simpa using ht'.eventually (hb.mono fun _ h => h.2)) ha hb'
  have hA : TendstoLocallyUniformlyOn (fun i => (d (φ (ψ i))).A) H atTop S := by
    simp only [Complex.ofReal_one,one_mul] at ht''
    exact ht''
  have he := left_iterated_limit hs hm (φ := φ ∘ ψ) (fun i => d (φ (ψ i))) hA
    (g := fun x => D 0 / D x) (fun _ h => (hl.tendsto_at h).comp ht') j
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp he ε hε).exists
  exact (hbad (ψ i)).not_gt (hi _ (hx' (ψ i)))

theorem jet_remainder_vanish (hκ : 1 < κ) (C : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^(j+1)*(C/κ^n)) atTop (𝓝 0) := by
  have hp : 0 < κ := zero_lt_one.trans hκ
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one (j+1)
    (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ hκ)).comp (tendsto_add_atTop_nat 1)).mul_const (κ*C)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,inv_pow,pow_succ κ]
  field_simp

/-- The polynomial factor in the error bound is uniform along the
sequence for fixed order j. Only n ≥ j is used. -/
theorem jet_rate (hκ : 1 < κ) (d : ∀ n, Data n) (C : ℝ)
    (ht : ∀ᶠ n : ℕ in atTop, κ^n * ‖(d n).tail‖ ≤ C) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (d n).raw.value (Icc 0 1) x - iteratedDeriv j (d n).left x| ≤
        ((n:ℝ)+1)^(j+1)*(C/κ^n) := by
  have hk := zero_lt_one.trans hκ
  filter_upwards [ht,eventually_ge_atTop j] with n hn hj
  intro x hx
  apply (jet_remainder_le _ hx hj).trans
  have hv : ‖(d n).tail‖ ≤ C/κ^n := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  refine mul_le_mul ?_ hv (norm_nonneg _) (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow (n+1) (j+1)

end TetrationEnergy.Single

