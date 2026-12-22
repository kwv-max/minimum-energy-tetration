import TetrationEnergy.Single.Rate.Rescale.WeightLimits

/-! Failure of the improved weighted estimate supplies a normalized escape.
The limit point of the witnesses lies in the closed upper half-disk.
No compactness hypothesis on a sequence of approximants is needed. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Metric Filter Topology

variable {L κ T d u δ ν : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}

private theorem gap_uniform {φ : ℕ → ℕ} (v : ∀ i, Data (φ i)) (c : ℕ → ℝ)
    (hc : ∀ i, 0 < c i) {R : ℝ}
    (ht : Tendsto (fun i => c i * decay (2*(ν-1)) (φ i)) atTop (𝓝 0))
    (hg : ∀ i, Controlled T (ν-2) (R * decay (2*(ν-1)) (φ i))
      (first X S (v i) - second L X S (v i))) :
    TendstoUniformlyOn (fun i z => window T (ν-2) z *
      ‖scaledFirst X S (v i) (c i) z - scaledSecond L X S (v i) (c i) z‖) 0 atTop disk := by
  have h := ht.const_mul R
  rw [mul_zero] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi z hz
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg
    (mul_nonneg (window_pos _ _ hz).le (norm_nonneg _)), scaledFirst, scaledSecond,
    ← mul_sub, window_scale T _ z _ (hc i).le]
  exact ((mul_le_mul_of_nonneg_left (hg i z hz) (hc i).le).trans_eq
    (mul_left_comm _ _ _)).trans_lt hi

/-- A subsequence of the original data witnesses every failure of the
improved estimate. Both the coarse bounds and exact gluing are retained. -/
theorem escape_of_not_controlled (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hν : 4 < ν) (v : ∀ n, Data n)
    (hg : ∀ n, (v n).Glued L)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      gauge L T X S n (v n) ≤ C * decay ν n ∧ κ^(n+1) * ‖(v n).tail‖ ≤ C * decay ν n)
    (hf : ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Controlled T (ν-2) (C * decay (2*(ν-1)) n) (first X S (v n)) ∧
      Controlled T (ν-2) (C * decay (2*(ν-1)) n) (second L X S (v n))) :
    ∃ e : Escape L κ T ν X S, ∀ i, e.data i = v (e.order i) := by
  obtain ⟨C, hC, hb⟩ := hb
  obtain ⟨R, hR, hr⟩ := gap_bound h.inside hL hs hν hC
  let a := decay (2*(ν-1))
  have ha (n : ℕ) : 0 < a n := by unfold a decay; positivity
  have bad (i : ℕ) : ∃ n ≥ i,
      (gauge L T X S n (v n) ≤ C * decay ν n ∧ κ^(n+1) * ‖(v n).tail‖ ≤ C * decay ν n) ∧
      ¬ (Controlled T (ν-2) (((i : ℝ)+1)*a n + 2*(R*a n)) (first X S (v n)) ∧
         Controlled T (ν-2) (((i : ℝ)+1)*a n + 2*(R*a n)) (second L X S (v n))) := by
    by_contra hn
    apply hf
    refine ⟨((i : ℝ)+1) + 2*R, by positivity, ?_⟩
    filter_upwards [hb, eventually_ge_atTop i] with n hco hni
    rw [add_mul, mul_assoc 2 R]
    exact of_not_not (fun hbad => hn ⟨n, hni, hco, hbad⟩)
  choose φ hφ hco hbad using bad
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hdif (i : ℕ) : Controlled T (ν-2) (R*a (φ i))
      (first X S (v (φ i)) - second L X S (v (φ i))) :=
    hr _ (hg _) (hco i).1
  have select (i : ℕ) := normalize_pair
    (controlled_of_growth (fields_growth h.inside hL hs (v (φ i))).1
      (Real.sqrt_nonneg _) (show 0 ≤ ν-2 by linarith)) (hdif i)
    (fun _ hw => first_conj h.inside hs h.symmetry _ hw)
    (mul_pos (by positivity : 0 < (i : ℝ)+1) (ha (φ i))) (hbad i)
  choose c w hc hw hu hsmall hF hG hlarge using select
  have ht : Tendsto (fun i => c i * a (φ i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (mul_pos (hc i) (ha _)).le) ?_
    intro i
    rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm (a _)]
    exact hsmall i
  obtain ⟨z, hz, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := w) (fun i => ball_subset_closedBall (hw i))
  let e : Escape L κ T ν X S := {
    order := φ ∘ ψ
    data := fun i => v (φ (ψ i))
    c := c ∘ ψ
    w := w ∘ ψ
    limit := z
    exponent := hν
    grows := hφ'.comp hψ.tendsto_atTop
    glued := fun _ => hg _
    bounds := ⟨C, hC, fun i => hco (ψ i)⟩
    positive := fun i => hc (ψ i)
    mem := fun i => hw (ψ i)
    upper := fun i => hu (ψ i)
    converges := hlim
    closed := hz
    first_bound := fun i => hF (ψ i)
    second_bound := fun i => hG (ψ i)
    large := fun i => hlarge (ψ i)
    small := ht.comp hψ.tendsto_atTop
    gap := gap_uniform (φ := φ ∘ ψ) (fun i => v (φ (ψ i))) (c ∘ ψ)
      (fun i => hc (ψ i)) (ht.comp hψ.tendsto_atTop) (fun i => hdif (ψ i)) }
  exact ⟨e, fun _ => rfl⟩

end TetrationEnergy.Single.Rate
