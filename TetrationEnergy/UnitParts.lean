import TetrationEnergy.Transport
import TetrationEnergy.SmoothJets

/-! 단위구간 약미분의 부분적분 공식.

시험함수의 양 끝값을 0으로 맞추기 위해 먼저 연속함수 b의 원시함수 a에
x ↦ a(x) - x a(1)이라는 보정을 한다. b를 q의 [0,t] 절단으로 보내면
각 항의 극한에 traceAt의 커널이 나타난다. 이 과정에서 점별 미분 가능성이나
L² 원소의 연속 대표를 추가로 가정하지 않는다.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {k i : ℕ} {u : Space k} {t m : ℝ}

private lemma pair_integral (i : ℕ) (u : Space k) {a : H} {f : ℝ → ℝ}
    (ha : (fun x => a x) =ᵐ[μ] f) :
    pairing k i a u = ∫ x in (0:ℝ)..1, f x * entry k i u x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  unfold pairing
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [Real.inner_apply, hx]

private lemma intH (v : H) : IntervalIntegrable v volume (0:ℝ) 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    ((Lp.memLp v).integrable (by norm_num))

private lemma intK (v : H) (t : ℝ) :
    IntervalIntegrable (fun x => kernel t x * v x) volume (0:ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact (kernel_mem t).integrable_mul (Lp.memLp v)

private lemma intPair (u : Space k) (i : ℕ) :
    pairing k i oneH u = ∫ x in (0:ℝ)..1, entry k i u x := by
  unfold oneH
  rw [pair_integral i u (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp]
  simp

/-- 왼쪽 닫힌 반직선의 지시함수로 수렴하는 연속 절단함수. -/
private lemma ramp (t : ℝ) :
    ∃ r : ℕ → ℝ → ℝ, (∀ n, Continuous (r n)) ∧ (∀ n x, ‖r n x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => r n x) atTop (𝓝 (if x ≤ t then 1 else 0)) := by
  refine ⟨fun n x => max 0 (min 1 (1 - n * (x - t))), fun n => by fun_prop, ?_, ?_⟩
  · intro n x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  intro x
  by_cases h : x ≤ t
  · rw [if_pos h]
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [min_eq_left (show (1:ℝ) ≤ 1 - n * (x-t) by
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.mpr h)
      linarith), max_eq_right zero_le_one]
  · rw [if_neg h]
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1 / (x-t)))] with n hn
    have he := (div_le_iff₀ (sub_pos.mpr (not_le.mp h))).mp hn
    exact (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr he))).symm

private lemma lim_mul (v : H) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hc : ∀ n, Continuous (f n))
    (hb : ∀ n x, x ∈ Icc (0:ℝ) 1 → ‖f n x‖ ≤ B)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, f n x * v x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, g x * v x)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply tendsto_integral_of_dominated_convergence (fun x => B * ‖v x‖)
  · exact fun n => (hc n).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable
  · exact (((Lp.memLp v).integrable (by norm_num)).norm.const_mul _)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n x hx) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (hl x hx).mul_const _

private lemma weak_aux (hu : Weak u) (hi : i+1 < k) {a b : ℝ → ℝ}
    (ha : ∀ x, HasDerivAt a (b x) x) (hb : Continuous b)
    (h0 : a 0 = 0) (h1 : a 1 = 0) :
    (∫ x in (0:ℝ)..1, b x * entry k i u x) +
     (∫ x in (0:ℝ)..1, a x * entry k (i+1) u x) = 0 := by
  have he : deriv a = b := funext fun x => (ha x).deriv
  have h : ContDiff ℝ 1 a := contDiff_one_iff_deriv.mpr
    ⟨fun x => (ha x).differentiableAt, he.symm ▸ hb⟩
  let test : Test := ⟨a,h,h0,h1,mem_unit h.continuous,mem_unit (h.continuous_deriv le_rfl)⟩
  have hw := hu i hi test
  unfold weakRow at hw
  rw [add_apply,pair_integral i u test.mem'.coeFn_toLp,
    pair_integral _ u test.mem.coeFn_toLp] at hw
  rw [← he]
  exact hw


/-- bₙ → 1_[0,t] q 이면 그 원시함수는 x ↦ p(min x t) - p(0)으로 수렴한다. -/
private lemma approx_primitive {p q : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (q x) x)
    (hq : Continuous q) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ (a b : ℕ → ℝ → ℝ) (B : ℝ), (∀ n x, HasDerivAt (a n) (b n x) x) ∧
      (∀ n, Continuous (b n)) ∧ (∀ n, a n 0 = 0) ∧
      (∀ n x, x ∈ Icc (0:ℝ) 1 → ‖b n x‖ ≤ B) ∧
      (∀ n x, x ∈ Icc (0:ℝ) 1 → ‖a n x‖ ≤ B) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => b n x) atTop (𝓝 ((Iic t).indicator q x))) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => a n x) atTop (𝓝 (p (min x t) - p 0))) := by
  obtain ⟨r,rc,rb,rl⟩ := ramp t
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hq.continuousOn
  let b := fun n x => r n x * q x
  let a := fun n x => ∫ s in (0:ℝ)..x, b n s
  have bc : ∀ n, Continuous (b n) := fun n => (rc n).mul hq
  have hb : ∀ n x, x ∈ Icc (0:ℝ) 1 → ‖b n x‖ ≤ B := by
    intro n x hx
    change ‖r n x * q x‖ ≤ B
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rb n x)).trans (hB x hx)
  have bl : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 ((Iic t).indicator q x)) := by
    intro x
    have e := (rl x).mul_const (q x)
    by_cases h : x ≤ t <;> simpa [b,Set.indicator,mem_Iic,h] using e
  refine ⟨a,b,B,fun n x => intervalIntegral.integral_hasDerivAt_right
    ((bc n).intervalIntegrable _ _) ((bc n).stronglyMeasurableAtFilter _ _) (bc n).continuousAt,
    bc,fun n => by simp [a],hb,?_,fun x _ => bl x,?_⟩
  · intro n x hx
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans
    · rw [sub_zero,abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right ((norm_nonneg _).trans (hB x hx)) hx.2
    intro y hy
    rw [uIoc_of_le hx.1] at hy
    exact hb n y ⟨hy.1.le,hy.2.trans hx.2⟩
  intro x hx
  have e : (∫ s in (0:ℝ)..x, (Iic t).indicator q s) = p (min x t) - p 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hp y)
      (hq.intervalIntegrable 0 (min x t))]
    rcases le_total x t with h|h
    · rw [min_eq_left h]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx.1] at hy
      exact indicator_of_mem (mem_Iic.mpr (hy.2.trans h)) _
    · rw [min_eq_right h]
      exact intervalIntegral.integral_indicator ⟨ht.1,h⟩
  rw [← e]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun n => (bc n).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hx.1] at hy
    exact hb n y ⟨hy.1.le,hy.2.trans hx.2⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y _ => bl y

/-- 양 끝값을 보정한 시험함수에 약미분 식을 적용하고 지배수렴을 쓴다. -/
private lemma weak_limit (hu : Weak u) (hi : i+1 < k) {p q : ℝ → ℝ}
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : Continuous q) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, ((Iic t).indicator q x - (p t - p 0)) * entry k i u x) +
    (∫ x in (0:ℝ)..1, (p (min x t) - p 0 - x * (p t - p 0)) * entry k (i+1) u x) = 0 := by
  obtain ⟨a,b,B,ha,hb,h0,bb,ab,bl,al⟩ := approx_primitive hp hq ht
  have ac : ∀ n, Continuous (a n) := fun n => continuous_iff_continuousAt.mpr
    fun x => (ha n x).continuousAt
  have a1 := al 1 (by simp)
  rw [min_eq_right ht.2] at a1
  have v := lim_mul (entry k i u) (B := B+B)
    (f := fun n x => b n x - a n 1)
    (fun n => (hb n).sub continuous_const)
    (fun n x hx => (norm_sub_le _ _).trans (add_le_add (bb n x hx) (ab n 1 (by simp))))
    (g := fun x => (Iic t).indicator q x - (p t - p 0)) (fun x hx => (bl x hx).sub a1)
  have w := lim_mul (entry k (i+1) u) (B := B+B)
    (f := fun n x => a n x - x * a n 1)
    (fun n => (ac n).sub (continuous_id'.mul continuous_const))
    (fun n x hx => (norm_sub_le _ _).trans (add_le_add (ab n x hx)
      (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)).trans (ab n 1 (by simp)))))
    (g := fun x => p (min x t) - p 0 - x * (p t - p 0))
    (fun x hx => (al x hx).sub (a1.const_mul x))
  apply tendsto_nhds_unique (v.add w)
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  symm
  exact weak_aux hu hi (a := fun x => a n x - x * a n 1) (b := fun x => b n x - a n 1)
    (fun x => by simpa only [one_mul] using (ha n x).fun_sub ((hasDerivAt_id' x).mul_const (a n 1)))
    ((hb n).sub continuous_const) (by simp [h0]) (by simp)

private lemma intInd {f : ℝ → ℝ} (h : IntervalIntegrable f volume (0:ℝ) 1) (t : ℝ) :
    IntervalIntegrable ((Iic t).indicator f) volume (0:ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h ⊢
  exact h.indicator measurableSet_Iic

private lemma weak_fst (v : H) {q : ℝ → ℝ} (hq : Continuous q) (ht : t ∈ Icc (0:ℝ) 1)
    (c : ℝ) :
    (∫ x in (0:ℝ)..1, ((Iic t).indicator q x - c) * v x) =
      (∫ x in (0:ℝ)..t, q x * v x) - c * (∫ x in (0:ℝ)..1, v x) := by
  have h := intInd ((intH v).continuousOn_mul hq.continuousOn) t
  rw [← intervalIntegral.integral_indicator (f := fun x => q x * v x) ht,
    show {x | x ≤ t} = Iic t from rfl, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h ((intH v).const_mul c)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Set.indicator,mem_Iic,sub_mul]
  split <;> simp

/-- 보정된 원시함수를 절단한 p와 두 점값 커널의 합으로 분해한다. -/
private lemma weak_snd (v : H) {p : ℝ → ℝ} (hc : Continuous p) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, (p (min x t) - p 0 - x * (p t - p 0)) * v x) =
      (∫ x in (0:ℝ)..t, p x * v x) - p t * (∫ x in (0:ℝ)..1, kernel t x * v x) +
        p 0 * (∫ x in (0:ℝ)..1, kernel 0 x * v x) := by
  have h := intInd ((intH v).continuousOn_mul hc.continuousOn) t
  have j := (intK v t).const_mul (p t)
  rw [← intervalIntegral.integral_indicator (f := fun x => p x * v x) ht,
    show {x | x ≤ t} = Iic t from rfl, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h j, ← intervalIntegral.integral_add (h.sub j)
    ((intK v 0).const_mul (p 0))]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le zero_le_one] at hx
  by_cases hy : x ≤ t
  · simp only [min_eq_left hy,Set.indicator,mem_Iic,if_pos hy,kernel,if_neg (not_lt.mpr hy),if_pos hx.1]
    ring
  · simp only [min_eq_right (not_le.mp hy).le,Set.indicator,mem_Iic,if_neg hy,kernel,
      if_pos (not_le.mp hy),if_pos hx.1]
    ring

private lemma real_unit (hu : Weak u) (hi : i+1 < k) {p q : ℝ → ℝ}
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : Continuous q) (ht : t ∈ Icc (0:ℝ) 1) :
    p t * traceAt k i t u - p 0 * traceAt k i 0 u =
      (∫ x in (0:ℝ)..t, p x * entry k (i+1) u x) +
      (∫ x in (0:ℝ)..t, q x * entry k i u x) := by
  have e := weak_limit hu hi hp hq ht
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  rw [weak_fst _ hq ht, weak_snd _ hc ht] at e
  unfold traceAt K
  rw [add_apply, add_apply, intPair, pair_integral _ _ (kernel_mem t).coeFn_toLp,
    pair_integral _ _ (kernel_mem 0).coeFn_toLp]
  linear_combination -e

private lemma zero_unit (i : ℕ) (u : Space k) (ht : t ∈ Icc (0:ℝ) 1) :
    pairing k i (K t) u - pairing k i (K 0) u = ∫ x in (0:ℝ)..t, entry k i u x := by
  unfold K
  rw [pair_integral _ _ (kernel_mem t).coeFn_toLp, pair_integral _ _ (kernel_mem 0).coeFn_toLp,
    ← intervalIntegral.integral_sub (intK _ t) (intK _ 0), ← intervalIntegral.integral_indicator ht]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le zero_le_one] at hx
  by_cases hy : x ≤ t
  · simp only [Set.indicator,mem_setOf_eq,if_pos hy,kernel,if_neg (not_lt.mpr hy),if_pos hx.1]
    ring
  · simp only [Set.indicator,mem_setOf_eq,if_neg hy,kernel,if_pos (not_le.mp hy),if_pos hx.1]
    ring

private lemma moment_int (u : Space k) (i : ℕ) {p : ℝ → ℂ}
    (hp : Continuous p) (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => p x * ↑(entry k i u x)) volume 0 t := by
  apply IntervalIntegrable.continuousOn_mul _ hp.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact IntegrableOn.mono_set (((Lp.memLp (entry k i u)).integrable
    (by norm_num)).ofReal (𝕜 := ℂ)) (Icc_subset_Icc le_rfl ht.2)

private lemma moment_diff (u : Space k) (i : ℕ) {p : ℝ → ℂ} (hp : Continuous p)
    (ht : t ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) :
    moment u i p 0 m - moment u i p 0 t = moment u i p t m :=
  intervalIntegral.integral_interval_sub_left (moment_int u i hp hm) (moment_int u i hp ht)

private lemma complex_unit (hu : Weak u) (hi : i+1 < k) {p q : ℝ → ℂ}
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : Continuous q) (ht : t ∈ Icc (0:ℝ) 1) :
    p t * ↑(traceAt k i t u) - p 0 * ↑(traceAt k i 0 u) =
      moment u (i+1) p 0 t + moment u i q 0 t := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  suffices h : ∀ l : ℂ →L[ℝ] ℝ,
      l (p t * ↑(traceAt k i t u) - p 0 * ↑(traceAt k i 0 u)) =
      l (moment u (i+1) p 0 t + moment u i q 0 t) by
    exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)
  intro l
  have hs : ∀ (z : ℂ) (r : ℝ), l (z * ↑r) = l z * r := by
    intro z r
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  unfold moment
  rw [map_sub,map_add,← l.intervalIntegral_comp_comm (moment_int u (i+1) hc ht),
      ← l.intervalIntegral_comp_comm (moment_int u i hq ht)]
  simp only [hs]
  exact real_unit hu hi (p := l ∘ p) (q := l ∘ q)
    (fun x => l.hasFDerivAt.comp_hasDerivAt x (hp x)) (l.continuous.comp hq) ht

/-- 약미분 조건에서 실수 구간 위의 복소 부분적분 공식을 얻는다. -/
theorem partsOnUnit : PartsOnUnit := by
  intro k u hu i hi p q hp hq hz t ht m hm
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  rw [← moment_diff u i hc ht hm]
  cases i with
  | zero =>
    have he : p = fun _ => p 0 := funext fun x =>
      is_const_of_deriv_eq_zero (fun y => (hp y).differentiableAt)
        (fun y => (hp y).deriv.trans (by rw [hz rfl]; rfl)) x 0
    simp only [jetValue,primitive,zero_unit 0 u ht,zero_unit 0 u hm]
    rw [he]
    unfold moment
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
    push_cast
    ring
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false, Nat.add_sub_cancel, jetValue]
    rw [← moment_diff u j hq ht hm]
    linear_combination complex_unit hu hi hp hq hm - complex_unit hu hi hp hq ht

end TetrationEnergy.Jets

