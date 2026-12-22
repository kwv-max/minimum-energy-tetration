import TetrationEnergy.Single.Warp.WarpVertical

/-! A holomorphic inverse on a covered horizontal strip. Its derivative is
bounded by 1/a. The same sharp Lipschitz constant survives at both boundaries,
which yields injectivity there without any boundary differentiability. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Filter Set Topology
open scoped NNReal ComplexConjugate

variable {σ : ℂ → ℂ} {b t : ℝ → ℝ} {l h a M : ℝ} {z w : ℂ}

/-- The inverse is only used on the specified target strip. -/
def chi (σ : ℂ → ℂ) (b t : ℝ → ℝ) : ℂ → ℂ :=
  Function.invFunOn σ (closedBand b t)

lemma pass_dist {U V : Set ℂ} (hu : U ⊆ V) (hd : V ⊆ closure U)
    (hf : ContinuousOn σ V)
    (hi : ∀ z ∈ U, ∀ w ∈ U, dist z w ≤ a * dist (σ z) (σ w))
    (hz : z ∈ V) (hw : w ∈ V) : dist z w ≤ a * dist (σ z) (σ w) := by
  obtain ⟨u,hu',h₁⟩ := mem_closure_iff_seq_limit.mp (hd hz)
  obtain ⟨v,hv',h₂⟩ := mem_closure_iff_seq_limit.mp (hd hw)
  have h₃ := (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₁,Eventually.of_forall fun i => hu (hu' i)⟩)
  have h₄ := (hf w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₂,Eventually.of_forall fun i => hu (hv' i)⟩)
  exact le_of_tendsto_of_tendsto' (h₁.dist h₂) ((h₃.dist h₄).const_mul a)
    (fun i => hi _ (hu' i) _ (hv' i))

namespace Vertical
variable (v : Vertical b t a σ) (hc : Covers σ b t l h)
include v hc

theorem chi_left_at (hz : z ∈ closedBand b t) (hs : σ z ∈ flat l h) :
    chi σ b t (σ z) = z :=
  (v.unique_at hc hz (Function.invFunOn_apply_mem hz) hs
    (Function.invFunOn_apply_eq hz).symm).symm

theorem chi_spec (hw : w ∈ flat l h) :
    chi σ b t w ∈ band b t ∧ σ (chi σ b t w) = w := by
  obtain ⟨z,hz,rfl⟩ := v.covers_open hc hw
  rw [v.chi_left_at hc (band_subset b t hz) hw]
  exact ⟨hz,rfl⟩

theorem chi_deriv (hw : w ∈ flat l h) :
    HasStrictDerivAt (chi σ b t) (deriv σ (chi σ b t w))⁻¹ w := by
  obtain ⟨hz,he⟩ := v.chi_spec hc hw
  have hd := v.strict_deriv hz
  have hl : ∀ᶠ z in 𝓝 (chi σ b t w), chi σ b t (σ z) = z := by
    filter_upwards [(band_open v.bottom v.top).eventually_mem hz,
      hd.hasDerivAt.continuousAt.eventually ((flat_open l h).eventually_mem
        (show σ (chi σ b t w) ∈ flat l h by rwa [he]))] with z h1 h2
    exact v.chi_left_at hc (band_subset b t h1) h2
  have h' := hd.to_local_left_inverse (ne_of_re (v.deriv_pos hz)) hl
  rwa [he] at h'

theorem chi_analytic : AnalyticOnNhd ℂ (chi σ b t) (flat l h) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw => (v.chi_deriv hc hw).hasDerivAt.differentiableAt.differentiableWithinAt)
    (flat_open l h)

theorem chi_norm_deriv (hw : w ∈ flat l h) : ‖deriv (chi σ b t) w‖ ≤ a⁻¹ := by
  rw [(v.chi_deriv hc hw).hasDerivAt.deriv,norm_inv]
  exact inv_anti₀ v.positive ((v.lower _ (v.chi_spec hc hw).1).trans (Complex.re_le_norm _))

theorem chi_re_deriv (hm : ∀ z ∈ band b t, ‖deriv σ z‖ ≤ M) (hw : w ∈ flat l h) :
    a/M^2 ≤ (deriv (chi σ b t) w).re := by
  rw [(v.chi_deriv hc hw).hasDerivAt.deriv]
  have hz := (v.chi_spec hc hw).1
  exact inverse_re_lower v.positive (v.lower _ hz) (hm _ hz)

theorem chi_lipschitz_open :
    LipschitzOnWith (⟨a⁻¹,inv_nonneg.mpr v.positive.le⟩ : ℝ≥0) (chi σ b t) (flat l h) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro z hz w hw
  rw [dist_eq_norm,dist_eq_norm]
  exact (flat_convex l h).norm_image_sub_le_of_norm_deriv_le
    (fun _ h => (v.chi_deriv hc h).hasDerivAt.differentiableAt)
    (fun _ h => v.chi_norm_deriv hc h) hw hz

/-- Every boundary target is attained. A Cauchy sequence coming from
the interior converges inside the closed band. -/
theorem covers_closed (ho : l < h) : SurjOn σ (closedBand b t) (closedFlat l h) := by
  intro w hw
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (closedFlat_subset_closure ho hw)
  have hi (i : ℕ) := v.chi_spec hc (hu i)
  have hseq := (v.chi_lipschitz_open hc).cauchySeq_comp ht.cauchySeq (range_subset_iff.mpr hu)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hseq
  have hm : ∀ᶠ i in atTop, (chi σ b t ∘ u) i ∈ closedBand b t :=
    Eventually.of_forall fun i => band_subset b t (hi i).1
  have hmem := (band_closed v.bottom v.top).mem_of_tendsto hz hm
  have he := (v.continuous z hmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hm⟩)
  exact ⟨z,hmem,tendsto_nhds_unique he (ht.congr' (Eventually.of_forall
    fun i => (hi i).2.symm))⟩

end Vertical

namespace Vertical
variable (v : Vertical b t a σ) (hf : FlatBoundary σ b t l h)
include v hf

theorem target_order : l < h := by
  rw [← (hf 0).1,← (hf 0).2]
  exact v.vertical_mono 0 (left_mem_Icc.mpr (v.ordered 0).le)
    (right_mem_Icc.mpr (v.ordered 0).le) (v.ordered 0)

theorem maps_open : MapsTo σ (band b t) (flat l h) := by
  intro u hu
  change (σ u).im ∈ Ioo l h
  rw [← (hf u.re).1,← (hf u.re).2,← v.vertical_image_open]
  exact ⟨u.im,hu,by simp [vertical]⟩

theorem maps_closed : MapsTo σ (closedBand b t) (closedFlat l h) := by
  intro u hu
  change (σ u).im ∈ Icc l h
  rw [← (hf u.re).1,← (hf u.re).2,← v.vertical_image]
  exact ⟨u.im,hu,by simp [vertical]⟩

theorem bijective_open : BijOn σ (band b t) (flat l h) :=
  ⟨v.maps_open hf,fun _ hz _ hw => v.unique_at hf.covers (band_subset b t hz)
    (band_subset b t hw) (v.maps_open hf hz),v.covers_open hf.covers⟩

theorem distance_closed (hz : z ∈ closedBand b t) (hw : w ∈ closedBand b t) :
    dist z w ≤ a⁻¹ * dist (σ z) (σ w) := by
  refine pass_dist (band_subset b t) (closedBand_subset_closure v.ordered)
    v.continuous ?_ hz hw
  intro x hx y hy
  have hm := v.maps_open hf
  have hi := (v.chi_lipschitz_open hf.covers).dist_le_mul _ (hm hx) _ (hm hy)
  rw [v.chi_left_at hf.covers (band_subset b t hx) (hm hx),
    v.chi_left_at hf.covers (band_subset b t hy) (hm hy)] at hi
  exact hi

theorem bijective_closed : BijOn σ (closedBand b t) (closedFlat l h) := by
  refine ⟨v.maps_closed hf, ?_, v.covers_closed hf.covers (v.target_order hf)⟩
  intro x hx y hy he
  have h' := v.distance_closed hf hx hy
  rw [he,dist_self,mul_zero] at h'
  exact dist_eq_zero.mp (le_antisymm h' dist_nonneg)

theorem chi_closed_left (hz : z ∈ closedBand b t) : chi σ b t (σ z) = z :=
  (v.bijective_closed hf).injOn.leftInvOn_invFunOn hz

theorem chi_closed_spec (hw : w ∈ closedFlat l h) :
    chi σ b t w ∈ closedBand b t ∧ σ (chi σ b t w) = w :=
  Function.invFunOn_pos ((v.bijective_closed hf).surjOn hw)

theorem chi_lipschitz :
    LipschitzOnWith (⟨a⁻¹,inv_nonneg.mpr v.positive.le⟩ : ℝ≥0) (chi σ b t) (closedFlat l h) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  obtain ⟨hx',ex⟩ := v.chi_closed_spec hf hx
  obtain ⟨hy',ey⟩ := v.chi_closed_spec hf hy
  have h' := v.distance_closed hf hx' hy'
  rwa [ex,ey] at h'

theorem chi_continuous : ContinuousOn (chi σ b t) (closedFlat l h) :=
  (v.chi_lipschitz hf).continuousOn

theorem chi_reflect
    (hb : ∀ x, b (-x) = b x) (ht : ∀ x, t (-x) = t x)
    (hs : ∀ u ∈ closedBand b t, σ (-conj u) = -conj (σ u)) (hw : w ∈ closedFlat l h) :
    chi σ b t (-conj w) = -conj (chi σ b t w) := by
  obtain ⟨hz,he⟩ := v.chi_closed_spec hf hw
  have hm : -conj (chi σ b t w) ∈ closedBand b t := by
    simpa only [closedBand,mem_setOf_eq,Complex.neg_re,Complex.neg_im,
      Complex.conj_re,Complex.conj_im,neg_neg,hb,ht] using hz
  have he' := hs _ hz
  rw [he] at he'
  rw [← he',v.chi_closed_left hf hm]

theorem chi_axis
    (hb : ∀ x, b (-x) = b x) (ht : ∀ x, t (-x) = t x)
    (hs : ∀ u ∈ closedBand b t, σ (-conj u) = -conj (σ u)) {s : ℝ}
    (hy : s ∈ Icc l h) : (chi σ b t (point 0 s)).re = 0 := by
  have he := v.chi_reflect hf hb ht hs (point_closedFlat.mpr hy : point 0 s ∈ closedFlat l h)
  have hz : -conj (point 0 s) = point 0 s := by apply Complex.ext <;> simp
  rw [hz] at he
  have hre := congrArg Complex.re he
  rw [Complex.neg_re,Complex.conj_re] at hre
  linarith

end Vertical
end TetrationEnergy.Single.Warp
