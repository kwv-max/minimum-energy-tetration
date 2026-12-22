import TetrationEnergy.Single.Rate.Estimates.StabilityCutoff

/-! Stability of the profile-subtracted gauge. A counterexample would
yield a sequence of unit mass whose scaled angular pairing and both
cutoff errors vanish, contradicting the four-mode estimate. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Strip

variable {L κ T d u δ ν : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}

/-- Exclusion of a normalized sequence. Only the scaled remainder must
stay bounded at the outer radius. No bound on c itself is imposed. -/
theorem no_concentration (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68) (hs : Profile L T d X H S)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ∀ i, Data (φ i))
    (hg : ∀ i, (v i).Glued L) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hn : ∀ i, c i * gauge L T X S (φ i) (v i) = 1)
    (hz : Tendsto (fun i => c i * budget κ ν (v i)) atTop (𝓝 0))
    {C : ℝ} (hb : ∀ i, |Arc.angularForm T (first X S (v i)) (second L X S (v i))| ≤
      C * gauge L T X S (φ i) (v i) * budget κ ν (v i)) : False := by
  have ht : TailBound κ v c := by
    apply TailBound.of_bound (B := 1) hc
    filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (show 0 ≤ decay ν (φ i) by unfold decay; positivity))
      (hc i).le).trans hi.le
  have hv := vanishing_of_tail h hL hs hφ v hg c hc
    (Eventually.of_forall fun i => (hn i).le) ht
  have hm := sin_pos_of_mem_Ioo h.inside.angle
  have he : δ ∈ Ioo 0 π := ⟨by linarith [hD.1], by linarith [hD.2, pi_gt_three]⟩
  have hr := ShiftGeometry.of_overlap h.inside hL he h.bottom h.top h.margin h.common
  exact impossible_traces (m := 2*π*sin T) (by positivity) hU.1 hU.2 hD.1 hD.2
    (fun i => scaledField (c i) (first X S (v i)) ∘ chi T)
    (fun i => scaledField (c i) (second L X S (v i)) ∘ chi T)
    (fun i => (residual_regular h.inside hL hs _ _).1)
    (fun i => (residual_regular h.inside hL hs _ _).2)
    (fun i => (residual_reflects h.inside hL hs h.symmetry _ _).1)
    (fun i => (residual_reflects h.inside hL hs h.symmetry _ _).2)
    (fun i => unit_size h.inside hL hs (v i) (hn i))
    (small_form h.inside hL hs v c hn hz hb)
    (error_cutoff hr h.inside hL h.radius he hs hφ v c hc (fun i => (hn i).le) ht hv 14)

/-- The angular estimate alone suffices for stability at any exponent. -/
theorem stable_of_angular (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68) (hs : Profile L T d X H S)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (v : Data n), v.Glued L →
      |Arc.angularForm T (first X S v) (second L X S v)| ≤
        C * gauge L T X S n v * budget κ ν v) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      gauge L T X S n v ≤ K * budget κ ν v := by
  obtain ⟨C, _, hC⟩ := hb
  by_contra hf
  simp only [eventually_atTop] at hf
  push Not at hf
  let N := gauge L T X S
  have bad (i : ℕ) : ∃ n ≥ i, ∃ v : Data n, v.Glued L ∧
      ((i : ℝ)+1) * budget κ ν v < N n v := hf (i+1) (by positivity) i
  choose φ hφ v hg hbad using bad
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hk := zero_lt_one.trans h.radius
  have pos (i : ℕ) : 0 < budget κ ν (v i) := by unfold budget decay; positivity
  have hn (i : ℕ) : 0 < N (φ i) (v i) :=
    (mul_pos (by positivity) (pos i)).trans (hbad i)
  let c := fun i => (N (φ i) (v i))⁻¹
  have hc (i : ℕ) : 0 < c i := inv_pos.mpr (hn i)
  have hc1 (i : ℕ) : c i * N (φ i) (v i) = 1 := inv_mul_cancel₀ (hn i).ne'
  have bound (i : ℕ) : c i * budget κ ν (v i) ≤ 1 / ((i : ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = c i * (((i : ℝ)+1) * budget κ ν (v i)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hbad i).le (hc i).le).trans_eq (hc1 i)
  have hz : Tendsto (fun i => c i * budget κ ν (v i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (mul_pos (hc i) (pos i)).le) bound
  exact no_concentration h hL hU hD hs hφ' v hg c hc hc1 hz (fun i => hC (v i) (hg i))

/-- Uniform estimate for all glued data of sufficiently large order,
specialized to the exponent range of the rate theorem. -/
theorem stable (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68) (hs : Profile L T d X H S)
    (_hν : 2 < ν)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (v : Data n), v.Glued L →
      |Arc.angularForm T (first X S v) (second L X S v)| ≤
        C * gauge L T X S n v * budget κ ν v) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      gauge L T X S n v ≤ K * budget κ ν v :=
  stable_of_angular h hL hU hD hs hb

end TetrationEnergy.Single.Rate
