import TetrationEnergy.Single.Orbit.OrbitPhysical

/-! The bounded part of the landing strip lies strictly inside Y.
Compactness of its inverse image in the disk controls the quotient
density there. Only the two unbounded ends need a quantitative argument. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology Metric
open scoped Real

variable {L T K K' : ℝ} {σ ψ D V X F : ℂ → ℂ} {z w y : ℂ}

/-- Unweighted density at a representative in a disk chart. -/
def density (T : ℝ) (F V : ℂ → ℂ) (w : ℂ) :=
  ‖logSpeed F (V w) * deriv V w‖^2 * ‖diskFactor T w‖ / (1 - ‖w‖^2)

/-- A representative with the bound required by OrbitCover. -/
def Reached (L T : ℝ) (X F : ℂ → ℂ) (K : ℝ) (y : ℂ) : Prop :=
  ∃ (V : ℂ → ℂ) (w : ℂ), (V = X ∨ V = image L X) ∧ w ∈ disk ∧ F (V w) = y ∧
    ‖logSpeed F (V w) * deriv V w‖^2 * ‖diskFactor T w‖ * weight y ≤ K * (1 - ‖w‖^2)

theorem disk_gap (hw : w ∈ disk) : 0 < 1 - ‖w‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide))

theorem Reached.mono (h : Reached L T X F K y) (hk : K ≤ K') : Reached L T X F K' y := by
  obtain ⟨V,w,hv,hw,he,hb⟩ := h
  exact ⟨V,w,hv,hw,he,hb.trans (mul_le_mul_of_nonneg_right hk (disk_gap hw).le)⟩

theorem Reached.of_density (hv : V = X ∨ V = image L X) (hw : w ∈ disk) (he : F (V w) = y)
    (hb : density T F V w * weight y ≤ K) : Reached L T X F K y := by
  rw [density,div_mul_eq_mul_div,div_le_iff₀ (disk_gap hw)] at hb
  exact ⟨V,w,hv,hw,he,hb⟩

theorem weight_le (y : ℂ) : weight y ≤ 1 := by
  rw [weight,min_le_iff]
  rcases le_total ‖y‖ 1 with hl|hh
  · exact Or.inl hl
  · exact Or.inr (inv_le_one_of_one_le₀ hh)

theorem weight_exp (z : ℂ) : weight (exp z) = Real.exp (-|z.re|) := by
  rw [weight,norm_exp,← Real.exp_neg]
  rcases le_total 0 z.re with hp|hn
  · rw [abs_of_nonneg hp,min_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos hn,neg_neg,min_eq_left (Real.exp_le_exp.mpr (by linarith))]

theorem compact_preimage {A : Set ℂ} (hv : Regular V) (hi : InjOn V disk)
    (ha : IsCompact A) (hm : A ⊆ V '' disk) :
    ∃ B ⊆ disk, IsCompact B ∧ A ⊆ V '' B := by
  let g := Function.invFunOn V disk
  have hs (x : ℂ) (hx : x ∈ A) : g x ∈ disk ∧ V (g x) = x := by
    obtain ⟨w,hw,rfl⟩ := hm hx
    rw [show g (V w) = w from hi.leftInvOn_invFunOn hw]
    exact ⟨hw,rfl⟩
  have hc : ContinuousOn g A := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := hm hx
    have hd := (hv.1.analyticOnNhd isOpen_ball _ hw).hasStrictDerivAt
    have h : HasStrictDerivAt g (deriv V w)⁻¹ (V w) := by
      apply hd.to_local_left_inverse (hv.2 _ hw)
      filter_upwards [isOpen_ball.eventually_mem hw] with v h' using hi.leftInvOn_invFunOn h'
    exact h.hasDerivAt.continuousAt.continuousWithinAt
  refine ⟨g '' A,image_subset_iff.mpr (fun x hx => (hs x hx).1),ha.image_of_continuousOn hc,?_⟩
  exact fun x hx => ⟨g x,mem_image_of_mem _ hx,(hs x hx).2⟩

namespace Shape
variable (s : Shape L T σ)
include s

theorem density_continuous (p : Sewing L ψ D) (hv : V = Maps.X L T σ ∨ V = image L (Maps.X L T σ)) :
    ContinuousOn (density T (W L T σ ψ) V) disk := by
  have hr : Regular V := hv.elim (fun e => e.symm ▸ s.X_regular_disk)
    (fun e => e.symm ▸ s.X_regular_disk.exp_image s.certificate.root.Lpos)
  have hm : MapsTo V disk (region L (Maps.X L T σ)) := by
    intro v h
    rcases hv with rfl|rfl
    · exact Or.inl (mem_image_of_mem _ h)
    · exact Or.inr (mem_image_of_mem _ h)
  have ha : ContinuousOn (logSpeed (W L T σ ψ)) (region L (Maps.X L T σ)) :=
    ((s.W_diff p).deriv s.open_region).continuousOn.div (s.W_diff p).continuousOn
      (fun x _ => W_ne _ _ _ _ x)
  exact ((((ha.comp hr.1.continuousOn hm).mul (hr.1.deriv isOpen_ball).continuousOn).norm.pow 2).mul
    (diskFactor_cont T).norm.continuousOn).div
      (continuousOn_const.sub (continuous_norm.continuousOn.pow 2))
      (fun _ hw => (disk_gap hw).ne')

theorem center_bound (p : Sewing L ψ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ half L, |z.re| ≤ 5.5 →
      Reached L T (Maps.X L T σ) (W L T σ ψ) K (exp (ψ z)) := by
  let A := {z : ℂ | z.re ∈ Icc (-5.5) 5.5 ∧ z ∈ core L}
  have ha : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  have hm : A ⊆ regionY σ T := fun _ hz => s.center_Y hz.2 (abs_le.mpr hz.1)
  have hc : ContinuousOn (J₀ L) A := fun _ hz =>
    (Maps.J_analytic L (s.regularU (s.subY (hm hz)))).continuousAt.continuousWithinAt
  let Y := image L (Maps.X L T σ)
  have hy : J₀ L '' A ⊆ Y '' disk := by rw [show Y '' disk = _ from s.Y_image]; exact image_mono hm
  obtain ⟨B,hB,hk,hc'⟩ := compact_preimage
    (s.X_regular_disk.exp_image s.certificate.root.Lpos) s.Y_inj (ha.image_of_continuousOn hc) hy
  obtain ⟨C,hC⟩ := hk.bddAbove_image ((s.density_continuous p (V := Y) (Or.inr rfl)).mono hB)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z hz ht => ?_⟩
  have hz' : z ∈ A := ⟨abs_le.mp ht,half_core L hz⟩
  obtain ⟨w,hw,he⟩ := hc' (mem_image_of_mem _ hz')
  apply Reached.of_density (V := Y) (Or.inr rfl) (hB hw)
  · change Y w = J₀ L z at he
    rw [he,s.W_J ψ (s.subY (hm hz')),lifted_self s.certificate ψ hz]
  · have hn : 0 ≤ density T (W L T σ ψ) Y w :=
      div_nonneg (by positivity) (disk_gap (hB hw)).le
    exact (mul_le_of_le_one_right hn (weight_le _)).trans
      ((hC (mem_image_of_mem _ hw)).trans (le_max_right _ _))

end Shape
end TetrationEnergy.Single.Orbit
