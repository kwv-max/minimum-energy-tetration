import TetrationEnergy.Single.Montel.MontelCayley
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The corner expansion from the welding identity

After applying a linearizing coordinate the two sides differ by a fixed
multiplier on one open arc and agree on the other. Multiplying each by
the complementary complex power makes the values agree on both arcs.
The joined germ has a simple zero. Dividing by the local parameter
recovers the two analytic units in the corner expansions.
-/
noncomputable section
namespace TetrationEnergy.Single.Corner
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {a β z : ℂ} {X W ξ F : ℂ → ℂ}

structure Side (a : ℂ) (F : ℂ → ℂ) : Prop where
  continuous : ContinuousWithinAt F (closedBall (0 : ℂ) 1) a
  analytic : ∀ᶠ z in 𝓝[≠] a, ‖z‖ ≤ 1 → AnalyticAt ℂ F z

theorem Side.comp (h : Side a F) (hξ : AnalyticAt ℂ ξ (F a)) : Side a (ξ ∘ F) := by
  refine ⟨hξ.continuousAt.comp_continuousWithinAt h.continuous, ?_⟩
  have hh := eventually_nhdsWithin_iff.mp (h.continuous.eventually hξ.eventually_analyticAt)
  filter_upwards [h.analytic, hh.filter_mono nhdsWithin_le_nhds] with z hz hh hle
  exact (hh (mem_closedBall_zero_iff.mpr hle)).comp (hz hle)

/-- The reflected chart on the exterior side of the circle. -/
theorem Side.outside (h : Side a⁻¹ F) (ha : a ≠ 0) :
    ContinuousWithinAt (fun z => F z⁻¹) {z : ℂ | 1 ≤ ‖z‖} a ∧
    ∀ᶠ z in 𝓝[≠] a, 1 ≤ ‖z‖ → AnalyticAt ℂ (fun z => F z⁻¹) z := by
  have ht : ContinuousAt (fun z : ℂ => z⁻¹) a := continuousAt_id.inv₀ ha
  have hm : MapsTo (fun z : ℂ => z⁻¹) {z : ℂ | 1 ≤ ‖z‖} (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, norm_inv]
    exact (inv_le_one₀ (zero_lt_one.trans_le hz)).mpr hz
  refine ⟨h.continuous.comp ht.continuousWithinAt hm, ?_⟩
  have hb := ht.eventually (eventually_nhdsWithin_iff.mp h.analytic)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne ha)] with z hz hn hz0 hle
  have hne : z⁻¹ ≠ a⁻¹ := fun he => hn (inv_injective he)
  exact (hz hne (mem_closedBall_zero_iff.mp (hm hle))).comp (analyticAt_id.inv hz0)

structure Welding (a β : ℂ) (X W ξ : ℂ → ℂ) : Prop where
  point : ‖a‖ = 1
  nonreal : a.im ≠ 0
  exponent : β.re ∈ Ioo (0 : ℝ) 1
  inside : Side a X
  outside : Side a⁻¹ W
  endpoint : W a⁻¹ = X a
  analytic : AnalyticAt ℂ ξ (X a)
  zero : ξ (X a) = 0
  regular : deriv ξ (X a) ≠ 0
  arcs : ∀ᶠ z in 𝓝[≠] a, ‖z‖ = 1 →
    ξ (W z⁻¹) = (if z.re < a.re then 1 else multiplier a β) * ξ (X z)
  separation : ∃ᶠ z in 𝓝[ball (0 : ℂ) 1] a, ‖z-a‖ ≤ ‖X z-X a‖

def innerPiece (a β : ℂ) (X ξ : ℂ → ℂ) (z : ℂ) : ℂ :=
  cay a z ^ (1-β) * ξ (X z)

def outerPiece (a β : ℂ) (W ξ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (phase a β) * ((-cay a z) ^ (1-β) * ξ (W z⁻¹))

def joined (a β : ℂ) (X W ξ : ℂ → ℂ) : ℂ → ℂ :=
  join (innerPiece a β X ξ) (outerPiece a β W ξ)

theorem Welding.ne_zero (h : Welding a β X W ξ) : a ≠ 0 :=
  norm_ne_zero_iff.mp (h.point.trans_ne one_ne_zero)

theorem Welding.analytic_joined (h : Welding a β X W ξ) :
    AnalyticAt ℂ (joined a β X W ξ) a := by
  have hi := h.inside.comp h.analytic
  have hw : AnalyticAt ℂ ξ (W a⁻¹) := h.endpoint.symm ▸ h.analytic
  obtain ⟨hc, ho⟩ := (h.outside.comp hw).outside h.ne_zero
  have hp : 0 < (1-β).re := by simpa using sub_pos.mpr h.exponent.2
  have hca := (cay_analytic_center h.ne_zero).continuousAt
  have hsi : ContinuousAt (fun z => cay a z ^ (1-β)) a :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by rw [cay_zero]; simp)) hp).comp hca
  have hso : ContinuousAt (fun z => (-cay a z) ^ (1-β)) a :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [cay_zero])) hp).comp hca.neg
  have hn : ∀ᶠ z in 𝓝[≠] a, a+z ≠ 0 := by
    have hh : ContinuousAt (fun z => a+z) a := continuousAt_const.add continuousAt_id
    have hna : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h.ne_zero
    exact (hh.eventually_ne hna).filter_mono nhdsWithin_le_nhds
  apply analyticAt_join (F := innerPiece a β X ξ) (G := outerPiece a β W ξ)
    h.point (hsi.continuousWithinAt.mul hi.continuous)
    (continuousWithinAt_const.mul (hso.continuousWithinAt.mul hc))
  · change cay a a ^ (1-β) * ξ (X a) = Complex.exp (phase a β) *
      ((-cay a a) ^ (1-β) * ξ (W a⁻¹))
    rw [h.endpoint, h.zero]
    simp
  · filter_upwards [hi.analytic, hn, self_mem_nhdsWithin] with z hz hn hne hle
    exact ((cay_analytic hn).cpow analyticAt_const (cay_in h.point hle hne hn)).mul (hz hle)
  · filter_upwards [ho, hn, self_mem_nhdsWithin] with z hz hn hne hle
    exact analyticAt_const.mul
      (((cay_analytic hn).neg.cpow analyticAt_const (cay_out h.point hle hne hn)).mul (hz hle))
  · filter_upwards [jump h.point h.nonreal β, h.arcs] with z hz he hz'
    change cay a z ^ (1-β) * ξ (X z) = Complex.exp (phase a β) *
      ((-cay a z) ^ (1-β) * ξ (W z⁻¹))
    rw [hz hz', he hz']
    ring

private theorem recover {u Y A : ℂ} (hn : u ≠ 0)
    (he : u ^ (1-β) * Y = u * A) : Y = u ^ β * A := by
  apply mul_left_cancel₀ hn
  calc
    u * Y = u ^ β * (u ^ (1-β) * Y) := by
      rw [← mul_assoc, ← Complex.cpow_add _ _ hn, show β + (1-β) = 1 by ring, Complex.cpow_one]
    _ = _ := by rw [he, mul_left_comm]

theorem Welding.normal_forms (h : Welding a β X W ξ) :
    (∃ B : ℂ → ℂ, AnalyticAt ℂ B a ∧ B a ≠ 0 ∧ ∀ᶠ z in 𝓝 a,
      ‖z‖ ≤ 1 → z ≠ a → ξ (X z) = cay a z ^ β * B z) ∧
      CornerFormAt a β.re X ∧ CornerFormAt a⁻¹ β.re W := by
  let H := joined a β X W ξ
  let G := dslope H a
  have hH : AnalyticAt ℂ H a := h.analytic_joined
  have hG : AnalyticAt ℂ G a := analyticAt_dslope hH
  have ha := h.point
  have hna : a+a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h.ne_zero
  have hH0 : H a = 0 := by
    simp only [H, joined, join, if_pos ha.le, innerPiece, h.zero, mul_zero]
  have hEq (z : ℂ) : (z-a)*G z = H z := by
    rw [← smul_eq_mul, sub_smul_dslope, hH0, sub_zero]
  let B := fun z => -(a+z) * G z
  have hB : AnalyticAt ℂ B a := (analyticAt_const.add analyticAt_id).neg.mul hG
  have hn : ∀ᶠ z in 𝓝 a, a+z ≠ 0 := by
    have hh : ContinuousAt (fun z => a+z) a := continuousAt_const.add continuousAt_id
    exact hh.eventually_ne hna
  have hr : ∀ᶠ z in 𝓝 a, ‖z‖ ≤ 1 → z ≠ a →
      cay a z ∈ Complex.slitPlane ∧ ξ (X z) = cay a z ^ β * B z := by
    filter_upwards [hn] with z hn' hz' hne
    have hs := cay_in ha hz' hne hn'
    refine ⟨hs, recover (Complex.slitPlane_ne_zero hs) ?_⟩
    have hH' : H z = cay a z ^ (1-β) * ξ (X z) := if_pos hz'
    rw [← hH', ← hEq]
    unfold B
    rw [← mul_assoc, mul_neg, cay, div_mul_cancel₀ _ hn', neg_sub]
  have he : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a,
      cay a z ∈ Complex.slitPlane ∧ ξ (X z) = cay a z ^ β * B z := by
    filter_upwards [self_mem_nhdsWithin, hr.filter_mono nhdsWithin_le_nhds] with z hz he
    have hz' := mem_ball_zero_iff.mp hz
    exact he hz'.le (fun e => hz'.ne (e ▸ ha))
  have hca := cay_analytic_center h.ne_zero
  have hBn : B a ≠ 0 := unit_ne_zero ha h.exponent.1
    (h.inside.continuous.mono ball_subset_closedBall) h.analytic h.zero h.regular hca.continuousAt
    (cay_zero a) hB (he.mono fun _ hz => hz.2) h.separation
  have hGn : G a ≠ 0 := fun hz => hBn (by simp [B, hz])
  refine ⟨⟨B, hB, hBn, hr.mono (fun _ hh hz hn => (hh hz hn).2)⟩,
    ⟨β, ξ, cay a, B, rfl, h.analytic, h.regular, hca, cay_zero a, cay_deriv h.ne_zero,
      hB, hBn, he⟩, ?_⟩
  let C := fun q => ((a+q⁻¹) * G q⁻¹) / Complex.exp (phase a β)
  have hGi : AnalyticAt ℂ G (a⁻¹)⁻¹ := by rw [inv_inv]; exact hG
  have hi : AnalyticAt ℂ (fun q : ℂ => q⁻¹) a⁻¹ := analyticAt_id.inv (inv_ne_zero h.ne_zero)
  have hC : AnalyticAt ℂ C a⁻¹ := ((analyticAt_const.add hi).mul (hGi.comp hi)).div
    analyticAt_const (Complex.exp_ne_zero _)
  have hCn : C a⁻¹ ≠ 0 := by
    unfold C
    rw [inv_inv]
    exact div_ne_zero (mul_ne_zero hna hGn) (Complex.exp_ne_zero _)
  refine ⟨β, ξ, outerCay a, C, rfl, by rw [h.endpoint]; exact h.analytic,
    by rw [h.endpoint]; exact h.regular, outerCay_analytic h.ne_zero,
    by simp [outerCay, cay_zero], outerCay_deriv h.ne_zero, hC, hCn, ?_⟩
  have hni : ∀ᶠ q in 𝓝 a⁻¹, a+q⁻¹ ≠ 0 := by
    have hh : ContinuousAt (fun q => a+q⁻¹) a⁻¹ := continuousAt_const.add hi.continuousAt
    exact hh.eventually_ne (show a+(a⁻¹)⁻¹ ≠ 0 by rw [inv_inv]; exact hna)
  filter_upwards [self_mem_nhdsWithin, hni.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne (inv_ne_zero h.ne_zero))]
    with q hq hn' hq0
  have hq' : 1 < ‖q⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr (mem_ball_zero_iff.mp hq)
  have hs := cay_out ha hq'.le (show q⁻¹ ≠ a from fun e => hq'.ne (e.symm ▸ ha.symm)) hn'
  refine ⟨hs, recover (Complex.slitPlane_ne_zero hs) ?_⟩
  have hH' : H q⁻¹ = Complex.exp (phase a β) *
      ((-cay a q⁻¹) ^ (1-β) * ξ (W q)) := by
    simp only [H, joined, join, if_neg hq'.not_ge, outerPiece, inv_inv]
  unfold C outerCay
  rw [← mul_div_assoc, eq_div_iff (Complex.exp_ne_zero _), mul_comm _ (Complex.exp _),
    ← hH', ← hEq, ← mul_assoc, neg_mul, cay, div_mul_cancel₀ _ hn', neg_sub]

theorem Welding.expansions (h : Welding a β X W ξ) :
    CornerFormAt a β.re X ∧ CornerFormAt a⁻¹ β.re W :=
  h.normal_forms.2

end TetrationEnergy.Single.Corner
