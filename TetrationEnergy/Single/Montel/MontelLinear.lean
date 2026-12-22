import TetrationEnergy.Single.Montel.MontelJoin
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Local linearization of a repelling fixed point

Normalized iterates of the local inverse have geometrically decreasing
increments on a small invariant disk. The locally uniform limit has
derivative one at the fixed point and solves the conjugacy equation.
-/
noncomputable section
namespace TetrationEnergy.Single.Koenigs
open Set Filter Topology Metric Real Function
variable {f : ℂ → ℂ} {a μ : ℂ} {q r M : ℝ}

private theorem contraction (hf : AnalyticAt ℂ f a) (h0 : f a = a)
    (hμ : deriv f a = μ) (hq : ‖μ‖ < q) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ DifferentiableOn ℂ f (ball a r) ∧
      ∀ z ∈ ball a r, ‖f z-a‖ ≤ q * ‖z-a‖ ∧ ‖f z-a-μ*(z-a)‖ ≤ M * ‖z-a‖^2 := by
  let u := dslope f a
  let v := dslope u a
  have hu : AnalyticAt ℂ u a := Corner.analyticAt_dslope hf
  have hv : AnalyticAt ℂ v a := Corner.analyticAt_dslope hu
  have hua : u a = μ := (dslope_same _ _).trans hμ
  let M := ‖v a‖+1
  have hu' : ∀ᶠ z in 𝓝 a, ‖u z‖ < q :=
    hu.continuousAt.norm.eventually (gt_mem_nhds (show ‖u a‖ < q by rwa [hua]))
  have hv' : ∀ᶠ z in 𝓝 a, ‖v z‖ < M :=
    hv.continuousAt.norm.eventually (gt_mem_nhds (by unfold M; linarith))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually_analyticAt.and (hu'.and hv'))
  refine ⟨r, M, hr, by unfold M; positivity, fun z hz =>
    (hb z hz).1.differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  obtain ⟨_, hu', hv'⟩ := hb z hz
  have h1 : (z-a)*u z = f z-a := by
    rw [← smul_eq_mul, sub_smul_dslope, h0]
  have h2 : (z-a)*v z = u z-μ := by
    rw [← smul_eq_mul, sub_smul_dslope, hua]
  have h3 : f z-a-μ*(z-a) = v z * (z-a)^2 := by
    rw [← h1]
    linear_combination -(z-a) * h2
  rw [h3, norm_mul, norm_pow, ← h1, norm_mul, mul_comm ‖z-a‖]
  exact ⟨mul_le_mul_of_nonneg_right hu'.le (norm_nonneg _),
    mul_le_mul_of_nonneg_right hv'.le (sq_nonneg _)⟩

def normalized (f : ℂ → ℂ) (a μ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (f^[n] z-a)/μ^n

private theorem increments (hn : μ ≠ 0) (hq : 0 < q) (hm : 0 < M)
    (hmap : MapsTo f (ball a r) (ball a r))
    (hb : ∀ z ∈ ball a r, ‖f z-a‖ ≤ q * ‖z-a‖ ∧ ‖f z-a-μ*(z-a)‖ ≤ M * ‖z-a‖^2)
    (z : ℂ) (hz : z ∈ ball a r) (n : ℕ) :
    dist (normalized f a μ n z) (normalized f a μ (n+1) z) ≤
      (M * r^2 / ‖μ‖) * (q^2 / ‖μ‖)^n := by
  have ht (k : ℕ) : ‖f^[k] z-a‖ ≤ q^k * r := by
    induction k with
    | zero =>
      rw [mem_ball, dist_eq_norm] at hz
      simpa using hz.le
    | succ k ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (hb _ (hmap.iterate k hz)).1.trans (mul_le_mul_of_nonneg_left ih hq.le)
  have he : normalized f a μ (n+1) z - normalized f a μ n z =
      (f (f^[n] z)-a-μ*(f^[n] z-a))/μ^(n+1) := by
    rw [normalized, normalized, iterate_succ_apply', pow_succ]
    field_simp
  rw [dist_comm, dist_eq_norm, he, norm_div, norm_pow]
  calc
    _ ≤ M * (q^n * r)^2 / ‖μ‖^(n+1) :=
      div_le_div_of_nonneg_right ((hb _ (hmap.iterate n hz)).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht n) _) hm.le))
        (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, pow_succ ‖μ‖ n, ← pow_mul, mul_comm n 2, pow_mul]
      ring

private theorem uniform_limit {V : ℕ → ℂ → ℂ} {s : Set ℂ}
    (hq : q ∈ Ico (0 : ℝ) 1)
    (hd : ∀ z ∈ s, ∀ n : ℕ, dist (V n z) (V (n+1) z) ≤ M * q^n) :
    ∃ ξ, TendstoLocallyUniformlyOn V ξ atTop s := by
  let ξ := fun z => limUnder atTop (fun n => V n z)
  have hc (z : ℂ) (hz : z ∈ s) : Tendsto (fun n => V n z) atTop (𝓝 (ξ z)) := by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (f := fun n => V n z) q M hq.2 (hd z hz))
    unfold ξ
    rwa [hx.limUnder_eq]
  refine ⟨ξ, TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).const_mul M).div_const (1-q)
  rw [mul_zero, zero_div] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto q M hq.2 (hd z hz) (hc z hz) n).trans_lt hn

theorem attracting (hf : AnalyticAt ℂ f a) (h0 : f a = a) (hμ : deriv f a = μ)
    (hm : ‖μ‖ ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ : ℂ → ℂ, AnalyticAt ℂ ξ a ∧ ξ a = 0 ∧ deriv ξ a = 1 ∧
      ∀ᶠ z in 𝓝 a, ξ (f z) = μ * ξ z := by
  have hn := norm_pos_iff.mp hm.1
  obtain ⟨q, hl, hu⟩ := exists_between (Real.lt_sqrt_self_iff.mpr ⟨hm.1.ne', hm.2⟩)
  have hq := hm.1.trans hl
  have hq1 : q < 1 := hu.trans ((Real.sqrt_lt hm.1.le zero_le_one).mpr (by simpa using hm.2))
  obtain ⟨r, M, hr, hM, hd, hb⟩ := contraction hf h0 hμ hl
  have hmap : MapsTo f (ball a r) (ball a r) := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    apply (hb _ hz).1.trans_lt
    rw [mem_ball, dist_eq_norm] at hz
    exact (mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans_lt hz
  have hrat : q^2 / ‖μ‖ ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hm.1).mpr ((Real.lt_sqrt hq.le).mp hu)⟩
  obtain ⟨ξ, ht⟩ := uniform_limit (V := normalized f a μ) hrat (increments hn hq hM hmap hb)
  have hds : ∀ᶠ n in atTop, DifferentiableOn ℂ (normalized f a μ n) (ball a r) :=
    Eventually.of_forall (fun n => ((hd.iterate hmap n).sub_const a).div_const _)
  have ha := mem_ball_self (x := a) hr
  have hξ := (ht.differentiableOn hds isOpen_ball).analyticOnNhd isOpen_ball a ha
  refine ⟨ξ, hξ, tendsto_nhds_unique (ht.tendsto_at ha) ?_,
    tendsto_nhds_unique ((ht.deriv hds isOpen_ball).tendsto_at ha) ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simp [normalized, iterate_fixed h0])
  · apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    have hd' := (((HasDerivAt.iterate a hf.differentiableAt.hasDerivAt h0 n).sub_const a).div_const (μ^n)).deriv
    change 1 = deriv (fun z => (f^[n] z-a)/μ^n) a
    rw [hd', hμ, div_self (pow_ne_zero _ hn)]
  · filter_upwards [ball_mem_nhds a hr] with z hz
    apply tendsto_nhds_unique (ht.tendsto_at (hmap hz))
    apply ((ht.tendsto_at hz).comp (tendsto_add_atTop_nat 1) |>.const_mul μ).congr'
    apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply, normalized, iterate_succ_apply, pow_succ]
    field_simp

/-- Koenigs coordinate at a repelling fixed point, normalized by ξ'(a)=1. -/
theorem repelling (hf : AnalyticAt ℂ f a) (h0 : f a = a) (hμ : deriv f a = μ)
    (hm : 1 < ‖μ‖) :
    ∃ ξ : ℂ → ℂ, AnalyticAt ℂ ξ a ∧ ξ a = 0 ∧ deriv ξ a = 1 ∧
      ∀ᶠ z in 𝓝 a, ξ (f z) = μ * ξ z := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans hm)
  have hd : deriv f a ≠ 0 := hμ.trans_ne hn
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g a := h0 ▸ hf.analyticAt_localInverse hd
  have hi : ∀ᶠ z in 𝓝 a, g (f z) = z := hf.hasStrictDerivAt.eventually_left_inverse hd
  have hg0 : g a = a := by simpa only [h0] using hi.self_of_nhds
  have hg' : deriv g a = μ⁻¹ := by
    have h : deriv g (f a) = (deriv f a)⁻¹ :=
      (hf.hasStrictDerivAt.to_localInverse hd).hasDerivAt.deriv
    rwa [h0, hμ] at h
  have hinv : ‖μ⁻¹‖ ∈ Ioo (0 : ℝ) 1 := by
    rw [norm_inv]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ hm⟩
  obtain ⟨ξ, hξ, hξ0, hξ', he⟩ := attracting hg hg0 hg' hinv
  have ht : Tendsto f (𝓝 a) (𝓝 a) := by simpa only [h0] using hf.continuousAt.tendsto
  refine ⟨ξ, hξ, hξ0, hξ', ?_⟩
  filter_upwards [hi, ht.eventually he] with z hi he
  rw [hi] at he
  rw [he, mul_inv_cancel_left₀ hn]

end TetrationEnergy.Single.Koenigs
