import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# A two-crossing criterion for the quadratic term

A sign change of the real part across two vertical chords forces the
second derivative of a normalized analytic function to be positive when
the first derivative vanishes. A finite product of small radial increments
gives the corresponding criterion for the logarithm of a nonvanishing map.
-/

set_option autoImplicit false
noncomputable section
open Complex Filter Metric Set
open scoped ComplexConjugate ComplexOrder Topology

namespace TetrationEnergy.Single.BoundarySign

variable {H F : ℂ → ℂ} {a b : ℝ}

private theorem positive_at_center {W : ℂ → ℂ}
    (hw : DiffContOnCl ℂ W (ball 0 1))
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (W z).re)
    (hp : ∃ z ∈ sphere (0 : ℂ) 1, 0 < (W z).re) :
    0 < (W 0).re := by
  let G := fun z => Complex.exp (-W z)
  have hd : DiffContOnCl ℂ G (ball 0 1) :=
    ⟨hw.differentiableOn.neg.cexp, hw.continuousOn.neg.cexp⟩
  have hh : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖G z‖ ≤ 1 := by
    rw [frontier_ball _ one_ne_zero]
    intro z hz
    unfold G
    rw [norm_exp, neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hs z hz)
  by_contra! h
  have hz : 1 ≤ ‖G 0‖ := by
    simpa only [G, norm_exp, neg_re, Real.one_le_exp_iff, neg_nonneg] using h
  have hm : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun _ hw' =>
    (norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hh (subset_closure hw')).trans hz
  obtain ⟨z, h₁, h₂⟩ := hp
  have he : ‖G z‖ = ‖G 0‖ :=
    norm_eqOn_closedBall_of_isMaxOn hd hm (sphere_subset_closedBall h₁)
  have hlt : ‖G z‖ < 1 := by
    simpa only [G, norm_exp, neg_re, Real.exp_lt_one_iff, neg_neg_iff_pos] using h₂
  exact hlt.not_ge (he.symm ▸ hz)

private theorem disk_dslope (h : DiffContOnCl ℂ H (ball 0 1)) :
    DiffContOnCl ℂ (dslope H 0) (ball 0 1) := by
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  exact ⟨(Complex.differentiableOn_dslope hn).mpr h.differentiableOn,
    (continuousOn_dslope (mem_of_superset hn subset_closure)).mpr
      ⟨h.continuousOn, h.differentiableOn.differentiableAt hn⟩⟩

private theorem deriv_two (ha : AnalyticOnNhd ℂ H (ball 0 1)) (h₀ : H 0 = 0) :
    deriv (deriv H) 0 = 2 * dslope (dslope H 0) 0 0 := by
  let Q := dslope H 0
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hq : DifferentiableOn ℂ Q (ball 0 1) :=
    (Complex.differentiableOn_dslope hn).mpr ha.differentiableOn
  have he : H = fun z => z * Q z := by
    funext z
    simpa [h₀, Q] using (sub_smul_dslope H 0 z).symm
  have hd : deriv H =ᶠ[𝓝 0] fun z => Q z + z * deriv Q z := by
    filter_upwards [hn] with z hz
    conv_lhs => rw [he]
    simpa [Pi.mul_def] using ((hasDerivAt_id' z).mul
      (hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
  have hq₀ := hq.analyticAt hn
  rw [hd.deriv_eq, dslope_same]
  simpa [two_mul, Q, Pi.add_def, Pi.mul_def] using (hq₀.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' _).mul hq₀.deriv.differentiableAt.hasDerivAt)).deriv

private def factor (a : ℝ) (z : ℂ) := 1 - 2 * (a : ℂ) * z + z ^ 2

private theorem factor_sphere (a : ℝ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    factor a z = ((2 * (z.re - a) : ℝ) : ℂ) * z := by
  have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hu : z * conj z = 1 := by simp [mul_conj, normSq_eq_norm_sq, hn]
  rw [factor, mul_sub, ofReal_sub, ← add_conj, ofReal_mul, ofReal_ofNat]
  linear_combination -hu

/-- The sign of the real quadratic term needs no symmetry. Vanishing
    of the constant and linear terms permits division by the square of the variable. -/
theorem second_deriv_re_pos
    (ha : AnalyticOnNhd ℂ H (ball 0 1)) (hc : ContinuousOn H (closedBall 0 1))
    (h₀ : H 0 = 0) (h₁ : deriv H 0 = 0)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (z.re - a) * (z.re - b) * (H z).re)
    (hp : ∃ z ∈ sphere (0 : ℂ) 1, 0 < (z.re - a) * (z.re - b) * (H z).re) :
    0 < (deriv (deriv H) 0).re := by
  let Q := dslope (dslope H 0) 0
  let W := fun z => factor a z * factor b z * Q z
  have hq : DiffContOnCl ℂ Q (ball 0 1) := by
    apply disk_dslope
    apply disk_dslope
    exact ⟨ha.differentiableOn, by rwa [closure_ball _ one_ne_zero]⟩
  have hw : DiffContOnCl ℂ W (ball 0 1) := by
    constructor
    · exact DifferentiableOn.mul (by unfold factor; fun_prop) hq.differentiableOn
    · exact ContinuousOn.mul (by unfold factor; fun_prop) hq.continuousOn
  have hqz (z : ℂ) : z * (z * Q z) = H z := by
    have hz : z * Q z = dslope H 0 z := by
      simpa [Q, dslope_same, h₁] using sub_smul_dslope (dslope H 0) 0 z
    rw [hz]
    simpa [h₀] using sub_smul_dslope H 0 z
  have hwz (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
      (W z).re = 4 * ((z.re - a) * (z.re - b) * (H z).re) := by
    have he : W z = ((4 * ((z.re - a) * (z.re - b)) : ℝ) : ℂ) * H z := by
      unfold W
      rw [factor_sphere a hz, factor_sphere b hz, ← hqz]
      push_cast
      ring
    rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_assoc]
  have ht : 0 < (W 0).re := by
    apply positive_at_center hw
    · intro z hz
      rw [hwz z hz]
      exact mul_nonneg (by norm_num) (hs z hz)
    · obtain ⟨z, hz, hs'⟩ := hp
      refine ⟨z, hz, ?_⟩
      rw [hwz z hz]
      exact mul_pos (by norm_num) hs'
  have hq₀ : 0 < (Q 0).re := by simpa [W, factor] using ht
  rw [deriv_two ha h₀, two_mul, add_re]
  exact add_pos hq₀ hq₀

/-- With real symmetry the second derivative itself is real and positive. -/
theorem second_deriv_pos
    (ha : AnalyticOnNhd ℂ H (ball 0 1)) (hc : ContinuousOn H (closedBall 0 1))
    (h₀ : H 0 = 0) (h₁ : deriv H 0 = 0)
    (hr : ∀ z ∈ ball (0 : ℂ) 1, H (conj z) = conj (H z))
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (z.re - a) * (z.re - b) * (H z).re)
    (hp : ∃ z ∈ sphere (0 : ℂ) 1, 0 < (z.re - a) * (z.re - b) * (H z).re) :
    0 < deriv (deriv H) 0 := by
  refine Complex.pos_iff.mpr ⟨second_deriv_re_pos ha hc h₀ h₁ hs hp, ?_⟩
  have he : conj ∘ H ∘ conj =ᶠ[𝓝 0] H := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    simp [hr z hz]
  have h := he.deriv.deriv_eq
  rw [deriv_conj_conj, deriv_conj_conj] at h
  have hi := congrArg Complex.im h
  simp at hi
  linarith

/-- A logarithm of a real-symmetric map, normalized at the center. -/
structure DiskLog (F H : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ H (ball 0 1)
  continuous : ContinuousOn H (closedBall 0 1)
  zero : H 0 = 0
  exp_eq : ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (H z) = F z
  conj_eq : ∀ z ∈ closedBall (0 : ℂ) 1, H (conj z) = conj (H z)

private theorem exp_sum_log_ratio (f : ℕ → ℂ) (n : ℕ) (hf : ∀ i ≤ n, f i ≠ 0) :
    Complex.exp (∑ i ∈ Finset.range n, Complex.log (f (i + 1) / f i)) * f 0 = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := hf n n.le_succ
    rw [Finset.sum_range_succ, Complex.exp_add, Complex.exp_log
        (div_ne_zero (hf _ le_rfl) hn), mul_comm, ← mul_assoc, mul_comm (f 0),
        ih (fun i hi => hf i (hi.trans n.le_succ)), mul_div_cancel₀ _ hn]

private theorem small_ratios (hc : ContinuousOn F (closedBall 0 1))
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      dist z w < δ → F z / F w ∈ slitPlane := by
  have hk := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn ⟨0, mem_closedBall_self one_pos.le⟩ hc.norm
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) _ (norm_pos_iff.mpr (hn x hx))
  refine ⟨δ, hd, fun z hz w hw hzw => ?_⟩
  have he : ‖F z / F w - 1‖ < 1 := by
    rw [div_sub_one (hn w hw), norm_div, div_lt_one (norm_pos_iff.mpr (hn w hw))]
    rw [← dist_eq_norm]
    exact (hu z hz w hw hzw).trans_le (hmin hw)
  simpa using mem_slitPlane_of_norm_lt_one he

/-- A finite partition of each radial segment gives a single branch on the
    entire closed disk. Uniform continuity and the positive minimum of the
    modulus put every successive ratio in the principal logarithm's domain. -/
theorem exists_diskLog
    (ha : AnalyticOnNhd ℂ F (ball 0 1)) (hc : ContinuousOn F (closedBall 0 1))
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0) (h₀ : F 0 = 1)
    (hr : ∀ z ∈ closedBall (0 : ℂ) 1, F (conj z) = conj (F z)) :
    ∃ H, DiskLog F H := by
  obtain ⟨δ, hδ, hu⟩ := small_ratios hc hn
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let n := k + 1
  have hn' : 0 < (n : ℝ) := by unfold n; positivity
  have hstep : 1 / (n : ℝ) < δ := by simpa [n] using hk
  let u := fun (i : ℕ) (z : ℂ) => (((i : ℝ) / n : ℝ) : ℂ) * z
  have hu_le (i : ℕ) (hi : i ≤ n) (z : ℂ) : ‖u i z‖ ≤ ‖z‖ := by
    unfold u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hn').mpr (by exact_mod_cast hi))
  have hmap (i : ℕ) (hi : i ≤ n) : MapsTo (u i) (closedBall 0 1) (closedBall 0 1) :=
    fun z hz => mem_closedBall_zero_iff.mpr
      ((hu_le i hi z).trans (mem_closedBall_zero_iff.mp hz))
  let G := fun i z => F (u i z)
  have hzG (i : ℕ) (hi : i ≤ n) : ∀ z ∈ closedBall (0 : ℂ) 1, G i z ≠ 0 :=
    fun _ hz => hn _ (hmap i hi hz)
  have hG (i : ℕ) (hi : i ≤ n) : ContinuousOn (G i) (closedBall 0 1) :=
    hc.comp (by unfold u; fun_prop) (hmap i hi)
  have hd (i : ℕ) (hi : i ≤ n) : DifferentiableOn ℂ (G i) (ball 0 1) := by
    apply ha.differentiableOn.comp (f := u i) (by unfold u; fun_prop)
    exact fun z hz => mem_ball_zero_iff.mpr ((hu_le i hi z).trans_lt (mem_ball_zero_iff.mp hz))
  have hslit (i : ℕ) (hi : i < n) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      G (i + 1) z / G i z ∈ slitPlane := by
    apply hu _ (hmap (i + 1) hi hz) _ (hmap i hi.le hz)
    have he : u (i + 1) z - u i z = ((1 / (n : ℝ) : ℝ) : ℂ) * z := by
      unfold u
      rw [← sub_mul, ← ofReal_sub, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hz)).trans_lt hstep
  let H := fun z => ∑ i ∈ Finset.range n, Complex.log (G (i + 1) z / G i z)
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiff : DifferentiableOn ℂ H (ball 0 1) := by
      apply DifferentiableOn.fun_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ((hd (i + 1) hi').div (hd i hi'.le)
        (fun z hz => hzG i hi'.le z (ball_subset_closedBall hz))).clog
          (fun z hz => hslit i hi' z (ball_subset_closedBall hz))
    exact hdiff.analyticOnNhd isOpen_ball
  · apply continuousOn_finsetSum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ((hG (i + 1) hi').div (hG i hi'.le) (hzG i hi'.le)).clog (hslit i hi')
  · simp [H, G, u, h₀]
  · intro z hz
    have he := exp_sum_log_ratio (fun i => G i z) n (fun i hi => hzG i hi z hz)
    have h0 : G 0 z = 1 := by simp [G, u, h₀]
    have h1 : G n z = F z := by simp [G, u]
    rw [h0, h1, mul_one] at he
    exact he
  · intro z hz
    have hconj (i : ℕ) (hi : i ≤ n) : G i (conj z) = conj (G i z) := by
      unfold G
      rw [← hr _ (hmap i hi hz)]
      simp [u]
    unfold H
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hconj _ hi', hconj _ hi'.le, ← map_div₀, Complex.log_conj _
      (mem_slitPlane_iff_arg.mp (hslit i hi' z hz)).1]

theorem DiskLog.re_eq (h : DiskLog F H) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
    (H z).re = Real.log ‖F z‖ := by
  rw [← h.exp_eq z hz, norm_exp, Real.log_exp]

private theorem DiskLog.deriv_near (h : DiskLog F H) :
    deriv F =ᶠ[𝓝 0] fun z => F z * deriv H z := by
  have he : F =ᶠ[𝓝 0] fun z => Complex.exp (H z) := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    exact (h.exp_eq z hz).symm
  filter_upwards [he, he.deriv, ball_mem_nhds (0 : ℂ) one_pos] with z he' hd hz
  rw [hd, he']
  exact (h.analytic z hz).differentiableAt.hasDerivAt.cexp.deriv

theorem DiskLog.deriv_eq (h : DiskLog F H) : deriv F 0 = deriv H 0 := by
  have h₀ := h.exp_eq 0 (mem_closedBall_self one_pos.le)
  rw [h.zero, Complex.exp_zero] at h₀
  simpa only [← h₀, one_mul] using h.deriv_near.eq_of_nhds

theorem DiskLog.second_deriv_eq (h : DiskLog F H) (h₁ : deriv H 0 = 0) :
    deriv (deriv F) 0 = deriv (deriv H) 0 := by
  have hh := h.analytic 0 (mem_ball_self one_pos)
  have hf : HasDerivAt F 0 0 := by
    have he : F =ᶠ[𝓝 0] fun z => Complex.exp (H z) := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
      exact (h.exp_eq z hz).symm
    simpa [h₁] using hh.differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq he
  have h₀ := h.exp_eq 0 (mem_closedBall_self one_pos.le)
  rw [h.zero, Complex.exp_zero] at h₀
  rw [h.deriv_near.deriv_eq]
  simpa only [Pi.mul_def, zero_mul, zero_add, ← h₀, one_mul] using
    (hf.mul hh.deriv.differentiableAt.hasDerivAt).deriv

/-- The two-chord test stated directly for the prescribed boundary log-modulus. -/
theorem DiskLog.second_deriv_pos_of_sign (h : DiskLog F H) (h₁ : deriv H 0 = 0)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (z.re - a) * (z.re - b) * Real.log ‖F z‖)
    (hp : ∃ z ∈ sphere (0 : ℂ) 1, 0 < (z.re - a) * (z.re - b) * Real.log ‖F z‖) :
    0 < deriv (deriv H) 0 := by
  refine second_deriv_pos (a := a) (b := b) h.analytic h.continuous h.zero h₁
    (fun z hz => h.conj_eq z (ball_subset_closedBall hz)) ?_ ?_
  · intro z hz
    rw [h.re_eq z (sphere_subset_closedBall hz)]
    exact hs z hz
  · obtain ⟨z, hz, hpos⟩ := hp
    refine ⟨z, hz, ?_⟩
    rwa [h.re_eq z (sphere_subset_closedBall hz)]

/-- The sublevel arc on the upper semicircle. At the two cuts themselves
    no estimate is needed, including when a cut is at a real endpoint. -/
structure UpperArc (F : ℂ → ℂ) (a b : ℝ) : Prop where
  inside : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → z.re ∈ Ioo a b → ‖F z‖ ≤ 1
  outside : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → z.re ∉ Icc a b → 1 ≤ ‖F z‖
  strict : ∃ z ∈ sphere (0 : ℂ) 1, z.re ∈ Ioo a b ∧ ‖F z‖ < 1

private theorem UpperArc.sign (h : UpperArc F a b) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1)
    (hi : 0 ≤ z.im) : 0 ≤ (z.re - a) * (z.re - b) * Real.log ‖F z‖ := by
  obtain ⟨_, _, ⟨ha, hb⟩, _⟩ := h.strict
  have hab := ha.trans hb
  rcases lt_trichotomy z.re a with hl | hl | hl
  · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le)
      (sub_nonpos.mpr (hl.trans hab).le))
      (Real.log_nonneg (h.outside z hz hi (fun hc => hl.not_ge hc.1)))
  · simp [hl]
  rcases lt_trichotomy z.re b with hr | hr | hr
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr hr.le))
      (Real.log_nonpos (norm_nonneg _) (h.inside z hz hi ⟨hl, hr⟩))
  · simp [hr]
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le))
      (Real.log_nonneg (h.outside z hz hi (fun hc => hr.not_ge hc.2)))

theorem DiskLog.second_deriv_pos_of_arc (h : DiskLog F H) (harc : UpperArc F a b)
    (h₁ : deriv H 0 = 0) : 0 < deriv (deriv H) 0 := by
  apply h.second_deriv_pos_of_sign (a := a) (b := b) h₁
  · intro z hz
    rcases le_total 0 z.im with hi | hi
    · exact harc.sign z hz hi
    have hz' : conj z ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere] using hz
    have he := harc.sign (conj z) hz' (by simpa using hi)
    rw [← h.re_eq _ (sphere_subset_closedBall hz'), h.conj_eq _ (sphere_subset_closedBall hz),
      conj_re, conj_re, h.re_eq _ (sphere_subset_closedBall hz)] at he
    exact he
  · obtain ⟨z, hz, ⟨hl, hr⟩, hn⟩ := harc.strict
    have hp : 0 < ‖F z‖ := by
      rw [← h.exp_eq z (sphere_subset_closedBall hz)]
      exact norm_pos_iff.mpr (Complex.exp_ne_zero _)
    exact ⟨z, hz, mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hr)) (Real.log_neg hp hn)⟩

/-- For a nonvanishing map meeting the upper-arc condition, the normalized
    logarithm has a simple or a strictly positive quadratic leading term. -/
theorem exists_diskLog_of_arc
    (ha : AnalyticOnNhd ℂ F (ball 0 1)) (hc : ContinuousOn F (closedBall 0 1))
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0) (h₀ : F 0 = 1)
    (hr : ∀ z ∈ closedBall (0 : ℂ) 1, F (conj z) = conj (F z))
    (harc : UpperArc F a b) :
    ∃ H, DiskLog F H ∧ (deriv H 0 = 0 → 0 < deriv (deriv H) 0) := by
  obtain ⟨H, h⟩ := exists_diskLog ha hc hn h₀ hr
  exact ⟨H, h, h.second_deriv_pos_of_arc harc⟩

/-- The same second-derivative conclusion for the original map. -/
theorem second_deriv_pos_of_arc
    (ha : AnalyticOnNhd ℂ F (ball 0 1)) (hc : ContinuousOn F (closedBall 0 1))
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0) (h₀ : F 0 = 1)
    (hr : ∀ z ∈ closedBall (0 : ℂ) 1, F (conj z) = conj (F z))
    (harc : UpperArc F a b) (h₁ : deriv F 0 = 0) :
    0 < deriv (deriv F) 0 := by
  obtain ⟨H, h, hpos⟩ := exists_diskLog_of_arc ha hc hn h₀ hr harc
  rw [h.deriv_eq] at h₁
  rw [h.second_deriv_eq h₁]
  exact hpos h₁

end TetrationEnergy.Single.BoundarySign
