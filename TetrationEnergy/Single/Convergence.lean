import TetrationEnergy.Single.Compact
import TetrationEnergy.Single.Taylor

/-! Final passage for the original single-derivative functional in integral
coordinates. The remaining hypotheses concern the complex charts. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L κ : ℝ} {N : Gauge} {D : ℝ → ℝ}

/-- Exterior Laurent coefficient estimate, needed only for the competitor. -/
def Exterior (L κ : ℝ) (N : Gauge) : Prop :=
  ∀ᶠ n : ℕ in atTop, κ^n * |lead n L| ≤ N n (polyData n L)

theorem coefficient_decay (hL : 0 < L) (hs : Stable L κ N) (he : Exterior L κ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, κ^n * |lead n L| ≤ C := by
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with n hn hen
  exact hen.trans (by simpa [cost,polyData] using hn _ ((glued_iff hL _).mpr (poly_fits n hL)))

theorem left_uniform (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0) (hc : CompactLift L κ N D)
    (d : ∀ n, Data n) (hg : ∀ n, (d n).Glued L) (B : ℝ)
    (hb : ∀ᶠ n in atTop, N n (d n) ≤ B ∧ cost κ (d n) ≤ B) :
    TendstoUniformlyOn (fun n => (d n).left) (fun x => D 0 / D x) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hf
  simp only [eventually_atTop] at hf
  push Not at hf
  choose φ hφ x hx hbad using hf
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨ψ,_,hu⟩ := scaled_subsequence hd hc φ ht (fun i => d (φ i)) (fun i => hg (φ i))
    (fun _ => 1) (fun _ => zero_lt_one) B (by simpa using ht.eventually hb)
    (tendsto_const_nhds (x := (1:ℝ)))
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  exact (not_lt.mpr (hbad (ψ j))) (by simpa using hj (x (ψ j)) (hx (ψ j)))

theorem remainder_vanish (hκ : 1 < κ) (C : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(C/κ^n)) atTop (𝓝 0) := by
  have hp : 0 ≤ κ⁻¹ := by
    have : 0 < κ := by linarith
    positivity
  have hl := inv_lt_one_of_one_lt₀ hκ
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hp hl).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp hl)).mul_const C
  rw [zero_add,zero_mul] at h
  apply h.congr'
  filter_upwards with n
  rw [pow_one,inv_pow]
  ring

theorem value_uniform (hκ : 1 < κ) (d : ∀ n, Data n)
    {G : ℝ → ℝ} (hu : TendstoUniformlyOn (fun n => (d n).left) G atTop (Icc 0 1))
    (C : ℝ) (ht : ∀ᶠ n : ℕ in atTop, κ^n * ‖(d n).tail‖ ≤ C) :
    TendstoUniformlyOn (fun n => (d n).value) G atTop (Icc 0 1) := by
  have hk : 0 < κ := by linarith
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [ht, (remainder_vanish hκ C).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)] with n hn he hf
  intro x hx
  have hh : ‖(d n).tail‖ ≤ C/κ^n := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hr := (remainder_le (d n) hx).trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have hr' : dist ((d n).left x) ((d n).value x) < ε/2 := by
    rw [dist_comm,Real.dist_eq]
    exact hr.trans_lt he
  exact (dist_triangle _ ((d n).left x) _).trans_lt
    ((add_lt_add (hf x hx) hr').trans_eq (add_halves ε))

/-- The bound can be any fixed multiple of the competitor's norm. -/
theorem near_minimum_of_stable (hL : 0 < L) (hκ : 1 < κ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ N D) (hst : Stable L κ N) (he : Exterior L κ N)
    (d : ∀ n, Data n) (hg : ∀ n, (d n).Glued L)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ n : ℕ in atTop, ‖(d n).density‖ ≤ M * |lead n L|) :
    TendstoUniformlyOn (fun n => (d n).value) (fun x => D 0 / D x) atTop (Icc 0 1) := by
  have hk : 0 < κ := by linarith
  obtain ⟨C,hC,hr⟩ := coefficient_decay hL hst he
  obtain ⟨K,hK,hgauge⟩ := hst
  have ht : ∀ᶠ n : ℕ in atTop, κ^n * ‖(d n).tail‖ ≤ M*C := by
    filter_upwards [hb,hr] with n hn hn'
    calc
      _ ≤ κ^n * (M*|lead n L|) := mul_le_mul_of_nonneg_left
        ((tail_le_density ((glued_iff hL _).mp (hg n))).trans hn) (by positivity)
      _ = M * (κ^n * |lead n L|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn' hm
  let B := 1 + κ*(M*C)
  apply value_uniform hκ d _ _ ht
  apply left_uniform hd hc d hg (max (K*B) B)
  filter_upwards [ht,hgauge] with n hn hn'
  have hbn : cost κ (d n) ≤ B := by
    rw [cost,pow_succ',mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hn hk.le) _
  exact ⟨((hn' _ (hg n)).trans (mul_le_mul_of_nonneg_left hbn hK.le)).trans (le_max_left _ _),
    hbn.trans (le_max_right _ _)⟩

theorem near_minimum_uniform (hL : 0 < L) (hκ : 1 < κ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ N D) (hs : StripEstimates L κ N) (he : Exterior L κ N)
    (d : ∀ n, Data n) (hg : ∀ n, (d n).Glued L)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ n : ℕ in atTop, ‖(d n).density‖ ≤ M * |lead n L|) :
    TendstoUniformlyOn (fun n => (d n).value) (fun x => D 0 / D x) atTop (Icc 0 1) := by
  exact near_minimum_of_stable hL hκ hd hc (stability hκ hd hc (boundary_with_interval hκ hs))
    he d hg hm hb

/-- Conditional on three independent analytic inputs for the chosen charts. -/
theorem single_uniform_of_charts (hL : 0 < L) (hκ : 1 < κ) (α : ℝ → ℝ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, deriv α x ≠ 0)
    (hc : CompactLift L κ N (deriv α)) (hs : StripEstimates L κ N) (he : Exterior L κ N) :
    TendstoUniformlyOn (fun n => (best n L).value)
      (fun x => deriv α 0 / deriv α x) atTop (Icc 0 1) := by
  refine near_minimum_uniform hL hκ hd hc hs he (fun n => best n L)
    (fun n => (glued_iff hL _).mpr (best_fits n hL)) zero_le_one ?_
  filter_upwards with n
  simpa using competitor_bound n hL

end TetrationEnergy.Single
