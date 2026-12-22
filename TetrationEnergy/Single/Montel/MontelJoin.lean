import TetrationEnergy.Single.Montel.MontelExpansion
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Joining the two sides of a corner

Equality on the unit circle away from the endpoint identifies analytic
germs. After multiplying by the complementary power, both pieces vanish
at the endpoint, so the remaining singularity is removable. To exclude
a second zero we need a lower bound only along a sequence in the disk.
-/
noncomputable section
namespace TetrationEnergy.Single.Corner
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {F G X u ξ B : ℂ → ℂ} {a β z : ℂ}

def join (F G : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then F z else G z

theorem analyticAt_join_of_eq (hf : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ G z)
    (hz : ‖z‖ = 1) (he : ∀ᶠ q in 𝓝 z, ‖q‖ = 1 → F q = G q) :
    AnalyticAt ℂ (join F G) z := by
  have hnt : (sphere (0 : ℂ) 1).Nontrivial := ⟨1, by simp, -1, by simp, by norm_num⟩
  have hq : ∃ᶠ q in 𝓝[≠] z, q ∈ sphere (0 : ℂ) 1 :=
    frequently_mem_iff_neBot.mpr ((isPreconnected_sphere (by simp) 0 1).preperfect_of_nontrivial
      hnt z (mem_sphere_zero_iff_norm.mpr hz))
  have he' := (hf.frequently_eq_iff_eventually_eq hg).mp
    (hq.mp ((he.filter_mono nhdsWithin_le_nhds).mono fun _ h hs =>
      h (mem_sphere_zero_iff_norm.mp hs)))
  apply hf.congr
  filter_upwards [he'] with q heq
  unfold join
  split <;> simp [heq]

theorem analyticAt_join (ha : ‖a‖ = 1)
    (hf : ContinuousWithinAt F (closedBall (0 : ℂ) 1) a)
    (hg : ContinuousWithinAt G {z : ℂ | 1 ≤ ‖z‖} a) (h0 : F a = G a)
    (hi : ∀ᶠ z in 𝓝[≠] a, ‖z‖ ≤ 1 → AnalyticAt ℂ F z)
    (ho : ∀ᶠ z in 𝓝[≠] a, 1 ≤ ‖z‖ → AnalyticAt ℂ G z)
    (he : ∀ᶠ z in 𝓝[≠] a, ‖z‖ = 1 → F z = G z) :
    AnalyticAt ℂ (join F G) a := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hi, ho, eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin]
      with z hF hG he' hz
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · apply AnalyticAt.differentiableAt
      apply (hF h.le).congr
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact (if_pos hq.le).symm
    · rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he'
      exact (analyticAt_join_of_eq (hF h.le) (hG h.ge) h he').differentiableAt
    · apply AnalyticAt.differentiableAt
      apply (hG h.le).congr
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with q hq
      exact (if_neg hq.not_ge).symm
  · change Tendsto (join F G) (𝓝 a) (𝓝 (join F G a))
    rw [show join F G a = F a from if_pos ha.le]
    apply tendsto_iff_forall_eventually_mem.mpr
    intro s hs
    have hf' := eventually_nhdsWithin_iff.mp (hf.tendsto.eventually hs)
    have hg' := eventually_nhdsWithin_iff.mp (hg.tendsto.eventually (h0 ▸ hs))
    filter_upwards [hf', hg'] with z hF hG
    unfold join
    split
    · exact hF (mem_closedBall_zero_iff.mpr ‹_›)
    · exact hG (le_of_not_ge ‹_›)

theorem analyticAt_dslope (hf : AnalyticAt ℂ F a) : AnalyticAt ℂ (dslope F a) a := by
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have hd : DifferentiableOn ℂ F (ball a r) := fun z hz =>
    (hh z hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (ball_mem_nhds a hr)).mpr hd).analyticOnNhd
    isOpen_ball a (mem_ball_self hr)

/-- An interior sequence with at least linear separation is enough.
In particular no derivative estimate near the corner is assumed. -/
theorem unit_ne_zero (ha : ‖a‖ = 1) (hβ : 0 < β.re)
    (hx : ContinuousWithinAt X (ball (0 : ℂ) 1) a)
    (hξ : AnalyticAt ℂ ξ (X a)) (hξ0 : ξ (X a) = 0) (hξ' : deriv ξ (X a) ≠ 0)
    (hu : ContinuousAt u a) (hu0 : u a = 0) (hb : AnalyticAt ℂ B a)
    (he : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, ξ (X z) = u z ^ β * B z)
    (hw : ∃ᶠ z in 𝓝[ball (0 : ℂ) 1] a, ‖z-a‖ ≤ ‖X z-X a‖) : B a ≠ 0 := by
  intro hb0
  have hp : ContinuousAt (fun z => u z ^ β) a :=
    (Complex.continuousAt_cpow_const_of_re_pos
      (Or.inl (by rw [hu0]; simp)) hβ).comp hu
  have ht : ContinuousWithinAt (fun z => ‖u z ^ β * dslope B a z‖) (ball (0 : ℂ) 1) a :=
    (hp.mul (continuousAt_dslope_same.mpr hb.differentiableAt)).norm.continuousWithinAt
  have hs := ((continuousAt_dslope_same.mpr hξ.differentiableAt).comp_continuousWithinAt hx).norm
  have hn : β ≠ 0 := fun h => hβ.ne (by rw [h, Complex.zero_re])
  have hl : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] a, ‖u z ^ β * dslope B a z‖ < ‖dslope ξ (X a) (X z)‖ :=
    ht.eventually_lt hs (by
      simpa [hu0, Complex.zero_cpow hn, dslope_same] using norm_pos_iff.mpr hξ')
  obtain ⟨z, hz, he', hl', hz'⟩ := (hw.and_eventually
    (he.and (hl.and self_mem_nhdsWithin))).exists
  have hne : z ≠ a := fun h => (mem_ball_zero_iff.mp hz').ne (h ▸ ha)
  have h1 : (X z-X a) * dslope ξ (X a) (X z) = ξ (X z) := by
    rw [← smul_eq_mul, sub_smul_dslope, hξ0, sub_zero]
  have h2 : (z-a) * (u z ^ β * dslope B a z) = u z ^ β * B z := by
    rw [mul_left_comm, ← smul_eq_mul (z-a), sub_smul_dslope, hb0, sub_zero]
  have hh := (mul_lt_mul_of_pos_left hl' (norm_sub_pos_iff.mpr hne)).trans_le
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  rw [← norm_mul, ← norm_mul, h1, h2, he'] at hh
  exact lt_irrefl _ hh

end TetrationEnergy.Single.Corner
