import TetrationEnergy.Single.Montel.MontelGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local complex powers at the two corners

Section 6 of the geometric argument gives the expansion in a local
coordinate ξ. We differentiate it on the open disk and pass the
two-sided derivative estimates to the closed arcs by continuity.
The imaginary part of β contributes only a bounded positive factor.
-/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {T p d L κ : ℝ} {X U F W J u g : ℂ → ℂ} {a β z : ℂ}

theorem norm_eq_one_of_corner (ha : a ∈ corners T) : ‖a‖ = 1 := by
  rcases ha with rfl | he
  · simp
  · rw [Set.mem_singleton_iff.mp he]
    simp

/-- Bounds proved only inside the disk pass to its open boundary arcs. -/
theorem CornerPower.of_ball (hc : ∀ z ∈ away T, ContinuousAt F z)
    (hp : ∀ a ∈ corners T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, c * ‖z-a‖^p ≤ ‖F z‖ ∧ ‖F z‖ ≤ C * ‖z-a‖^p) :
    CornerPower T p F := by
  intro a ha
  obtain ⟨c, C, hl, hu, hb⟩ := hp a ha
  refine ⟨c, C, hl, hu, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_nhds_nhdsWithin.mpr hb)] with z hz h
  have hn : z ≠ a := fun e => hz.2 (e.symm ▸ ha)
  haveI : NeBot (𝓝[ball (0 : ℂ) 1] z) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_ball _ one_ne_zero]; exact hz.1)
  have ht : ContinuousAt (fun q => ‖q-a‖^p) z :=
    (continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  have hF := (hc z hz).norm.continuousWithinAt (s := ball (0 : ℂ) 1)
  exact ⟨le_of_tendsto_of_tendsto (ht.continuousWithinAt.tendsto.const_mul c) hF.tendsto
    (h.mono fun _ he => he.1), le_of_tendsto_of_tendsto hF.tendsto
      (ht.continuousWithinAt.tendsto.const_mul C) (h.mono fun _ he => he.2)⟩

/-- A simple zero u and a continuous unit g give a two-sided estimate
for u^β g, uniform in the direction of approach to a. -/
theorem bounds_of_local_cpow (hu : DifferentiableAt ℂ u a) (h0 : u a = 0)
    (hu' : deriv u a ≠ 0) (hg : ContinuousWithinAt g (ball (0 : ℂ) 1) a) (hg' : g a ≠ 0)
    (he : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, u z ≠ 0 ∧ F z = u z ^ β * g z) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a,
      c * ‖z-a‖^β.re ≤ ‖F z‖ ∧ ‖F z‖ ≤ C * ‖z-a‖^β.re := by
  let M := fun z => ‖dslope u a z‖^β.re * ‖g z‖
  have hs : ‖dslope u a a‖ ≠ 0 := by rw [dslope_same]; exact norm_ne_zero_iff.mpr hu'
  have hm : ContinuousWithinAt M (ball (0 : ℂ) 1) a :=
    ((continuousAt_dslope_same.mpr hu).norm.rpow_const (Or.inl hs)).continuousWithinAt.mul hg.norm
  have hp : 0 < M a := mul_pos (Real.rpow_pos_of_pos
    (lt_of_le_of_ne (norm_nonneg _) hs.symm) _) (norm_pos_iff.mpr hg')
  let A := π * |β.im|
  refine ⟨M a / 2 / exp A, (M a + 1) / exp (-A), by positivity, by positivity, ?_⟩
  have hlow : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, M a / 2 < M z :=
    hm.eventually (lt_mem_nhds (by linarith))
  have hupp : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, M z < M a + 1 :=
    hm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [he, hlow, hupp] with z hz hl hh
  have harg : |(u z).arg * β.im| ≤ A := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hu_eq : ‖u z‖ = ‖z-a‖ * ‖dslope u a z‖ := by
    rw [← norm_mul, ← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
  have hF : ‖F z‖ = M z / exp ((u z).arg * β.im) * ‖z-a‖^β.re := by
    rw [hz.2, norm_mul, Complex.norm_cpow_of_ne_zero hz.1, hu_eq,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    dsimp only [M]
    ring
  rw [hF]
  have h1 := div_le_div₀ ((half_pos hp).le.trans hl.le) hl.le
    (exp_pos _) (exp_le_exp.mpr (abs_le.mp harg).2)
  have h2 := div_le_div₀ (by positivity : 0 ≤ M a + 1) hh.le
    (exp_pos _) (exp_le_exp.mpr (abs_le.mp harg).1)
  exact ⟨mul_le_mul_of_nonneg_right h1 (by positivity), mul_le_mul_of_nonneg_right h2 (by positivity)⟩

/-- Local normal form in a linearizing coordinate ξ. The constant and
the analytic unit in the expansion are combined into B. Only the open
disk needs a chosen branch, so u may approach either lip of the cut. -/
def CornerFormAt (a : ℂ) (d : ℝ) (W : ℂ → ℂ) : Prop :=
  ∃ (β : ℂ) (ξ u B : ℂ → ℂ),
    β.re = d ∧ AnalyticAt ℂ ξ (W a) ∧ deriv ξ (W a) ≠ 0 ∧
    AnalyticAt ℂ u a ∧ u a = 0 ∧ deriv u a ≠ 0 ∧
    AnalyticAt ℂ B a ∧ B a ≠ 0 ∧
    ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, u z ∈ Complex.slitPlane ∧ ξ (W z) = u z ^ β * B z

def CornerExpansion (T d : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ a ∈ corners T, CornerFormAt a d W

private theorem deriv_expansion {ξ B : ℂ → ℂ} (hW : DifferentiableAt ℂ W z)
    (hξ : AnalyticAt ℂ ξ (W z)) (hn : deriv ξ (W z) ≠ 0)
    (hu : AnalyticAt ℂ u z) (hB : AnalyticAt ℂ B z) (hs : u z ∈ Complex.slitPlane)
    (he : (ξ ∘ W) =ᶠ[𝓝 z] (fun q => u q ^ β * B q)) :
    deriv W z = u z ^ (β-1) *
      ((β * deriv u z * B z + u z * deriv B z) / deriv ξ (W z)) := by
  have h1 := (hξ.differentiableAt.hasDerivAt.comp z hW.hasDerivAt).deriv
  have h2 := ((hu.differentiableAt.hasDerivAt.cpow_const (c := β) hs).mul
    hB.differentiableAt.hasDerivAt).deriv
  have heq := h1.symm.trans (he.deriv_eq.trans h2)
  have hu_eq : u z ^ β = u z ^ (β-1) * u z := by
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hs), Complex.cpow_one,
      div_mul_cancel₀ _ (Complex.slitPlane_ne_zero hs)]
  rw [hu_eq] at heq
  rw [← mul_div_assoc, eq_div_iff hn]
  linear_combination heq

/-- The derivative, optionally multiplied by a nonvanishing factor J,
has the expected distance exponent. For the exterior chart W(z) = U(z)/z
we take J(z) = -z², so J W' is exactly the exterior Jacobian. -/
theorem CornerExpansion.power (h : CornerExpansion T d W) (hd : 0 < d)
    (hc : ∀ z ∈ away T, ContinuousAt F z)
    (hw : ∀ a ∈ corners T, ContinuousWithinAt W (ball (0 : ℂ) 1) a)
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → DifferentiableAt ℂ W z)
    (hJ : ∀ a ∈ corners T, ContinuousAt J a ∧ J a ≠ 0)
    (he : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F z = J z * deriv W z) :
    CornerPower T (d-1) F := by
  apply CornerPower.of_ball hc
  intro a ha
  obtain ⟨β, ξ, u, B, hβ, hξ, hn, hu, hu0, hun, hB, hBn, heq⟩ := h a ha
  have hβn : β ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hβ
    exact hd.ne hβ
  have ha0 : a ≠ 0 := fun e => not_corner_of_mem_ball T (mem_ball_self zero_lt_one) (e ▸ ha)
  let g := fun z => J z * ((β * deriv u z * B z + u z * deriv B z) / deriv ξ (W z))
  have hg : ContinuousWithinAt g (ball (0 : ℂ) 1) a :=
    (hJ _ ha).1.continuousWithinAt.mul
      ((((continuousAt_const.mul hu.deriv.continuousAt).mul hB.continuousAt).add
        (hu.continuousAt.mul hB.deriv.continuousAt)).continuousWithinAt.div
        (hξ.deriv.continuousAt.comp_continuousWithinAt (hw a ha)) hn)
  have hgn : g a ≠ 0 := by
    unfold g
    rw [hu0, zero_mul, add_zero]
    exact mul_ne_zero (hJ _ ha).2 (div_ne_zero (mul_ne_zero (mul_ne_zero hβn hun) hBn) hn)
  rw [show d-1 = (β-1).re by simp [hβ]]
  apply bounds_of_local_cpow hu.differentiableAt hu0 hun hg hgn
  have hu' := hu.eventually_analyticAt.filter_mono
    (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
  have hB' := hB.eventually_analyticAt.filter_mono
    (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr heq, heq, hu', hB',
    (hw _ ha).eventually hξ.eventually_analyticAt, (hw _ ha).eventually
      (hξ.deriv.continuousAt.eventually_ne hn),
    mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne ha0)]
    with z hz hlocal hs hu' hB' hξ' hn' hz0
  rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz)] at hlocal
  have hd := deriv_expansion (hW _ hz hz0) hξ' hn' hu' hB' hs.1
    (β := β) (hlocal.mono fun _ hh => hh.2)
  exact ⟨Complex.slitPlane_ne_zero hs.1, by rw [he _ hz hz0, hd, mul_left_comm]⟩

theorem DiskGeometry.of_expansion (hT : T ∈ Ioo (0 : ℝ) π) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn X (closedBall (0 : ℂ) 1)) (h0 : X 0 = 0)
    (ha : ∀ z ∈ away T, AnalyticAt ℂ X z) (hn : ∀ z ∈ away T, deriv X z ≠ 0)
    (hp : CornerExpansion T d X) : DiskGeometry T d X := by
  apply DiskGeometry.of_power hT hd.2 hc h0 ha hn
  refine hp.power hd.1 (fun z hz => (ha z hz).deriv.continuousAt) ?_
    (fun z hz _ => (ha z (ball_subset_away T hz)).differentiableAt)
    (J := fun _ => 1) (fun _ _ => ⟨continuousAt_const, one_ne_zero⟩) (fun _ _ _ => (one_mul _).symm)
  intro a ha'
  exact (hc a (mem_closedBall_zero_iff.mpr (norm_eq_one_of_corner ha').le)).mono
    ball_subset_closedBall

theorem ExteriorMap.of_expansion (hx : DiskGeometry T d X) (hd : 1/2 < d)
    (h0 : U 0 = κ) (hc : ContinuousOn U (closedBall (0 : ℂ) 1))
    (ha : ∀ z ∈ away T, AnalyticAt ℂ U z)
    (hn : ∀ z ∈ away T, exteriorJac U z ≠ 0)
    (hp : CornerExpansion T d (fun z => U z / z))
    (harc : ∀ z ∈ sphere (0 : ℂ) 1 \ corners T, U z = z * arcChart L T X z (conj z)) :
    ExteriorMap L κ T d X U := by
  refine ExteriorMap.of_power hx hd h0 hc ha hn ?_ harc
  have hc' : ∀ z ∈ away T, ContinuousAt (exteriorJac U) z := fun z hz =>
    (ha z hz).continuousAt.sub (continuousAt_id.mul (ha z hz).deriv.continuousAt)
  have hane : ∀ a ∈ corners T, a ≠ 0 :=
    fun a h => norm_ne_zero_iff.mp ((norm_eq_one_of_corner h).trans_ne one_ne_zero)
  refine hp.power (by linarith) hc' ?_ ?_ (J := fun z => -(z^2)) ?_ ?_
  · intro a h
    exact ((hc a (mem_closedBall_zero_iff.mpr (norm_eq_one_of_corner h).le)).mono ball_subset_closedBall).div
      continuousWithinAt_id (hane _ h)
  · intro z hz hz'
    exact (ha z (ball_subset_away T hz)).differentiableAt.div differentiableAt_id hz'
  · intro a h
    exact ⟨(continuousAt_id.pow 2).neg, neg_ne_zero.mpr (pow_ne_zero _ (hane _ h))⟩
  · intro z hz hz'
    have hD := ((ha z (ball_subset_away T hz)).differentiableAt.hasDerivAt.div
      (hasDerivAt_id' z) hz').deriv
    change exteriorJac U z = -(z^2) * deriv (U / fun z : ℂ => z) z
    rw [hD, exteriorJac]
    field_simp
    ring

end TetrationEnergy.Single
