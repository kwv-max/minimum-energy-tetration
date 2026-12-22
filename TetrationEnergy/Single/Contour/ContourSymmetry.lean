import TetrationEnergy.Single.Contour.ContourExteriorPath

/-!
# One half of the path suffices

Reflection of U follows from the real symmetry of X. We use the exterior
germ at z = 1 and the identity principle on the punctured closed disk.
No symmetry of the exterior map or second contour is assumed.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {X U : ℂ → ℂ} {γ : ℝ → ℂ} {κ L T d D : ℝ}

theorem mirror_analytic {F : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ F (conj z)) :
    AnalyticAt ℂ (mirror F) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [Complex.continuous_conj.continuousAt.eventually hf] with w hw
  exact differentiableAt_conj_conj_iff.mpr hw

theorem away_preconnected (T : ℝ) : IsPreconnected (away T) := by
  apply (convex_ball (0:ℂ) 1).isPreconnected.subset_closure (ball_subset_away T)
  rw [closure_ball _ one_ne_zero]
  exact fun _ hz => hz.1

/-- The analytic germ on a real segment beyond 1 fixes the reflection. -/
theorem exterior_reflection (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U)
    (hr : ∀ w ∈ ball (0:ℂ) 1, X (conj w) = conj (X w)) :
    ∀ z ∈ ball (0:ℂ) 1, U (conj z) = conj (U z) := by
  have h1 : (1:ℂ) ∈ away T := by
    simpa only [circleMap_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.ofReal_one,
      mul_one] using right_away hx.angle (show (0:ℝ) ∈ Ioo (-T) T by
        constructor <;> linarith [hx.angle.1])
  have ha := hu.arcs 1 ⟨mem_sphere_zero_iff_norm.mpr (norm_one),h1.2⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Ioi (1:ℝ)) (x := (1:ℝ))).tendsto
  have ht' : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change (t:ℂ) ≠ 1
    exact_mod_cast (show 1 < t from ht).ne'
  have hf : ∃ᶠ z in 𝓝[≠] (1:ℂ), U z = mirror U z := by
    apply ht'.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually ha,self_mem_nhdsWithin] with t he ht
    have hpos : 1 < t := ht
    have hm : (t:ℂ)⁻¹ ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      exact inv_lt_one_of_one_lt₀ hpos
    have hr' := hr _ hm
    rw [map_inv₀,Complex.conj_ofReal] at hr'
    have hg : arcChart L T X 1 (t:ℂ)⁻¹ = conj (arcChart L T X 1 (t:ℂ)⁻¹) := by
      unfold arcChart
      split
      · exact hr'
      · simp only [image, ← Complex.exp_conj,map_mul,Complex.conj_ofReal, ← hr']
    rw [mirror,Complex.conj_ofReal,he,map_mul,Complex.conj_ofReal, ← hg]
  have hU : AnalyticOnNhd ℂ U (away T) := hu.analytic
  have hV : AnalyticOnNhd ℂ (mirror U) (away T) :=
    fun z hz => mirror_analytic (hu.analytic _ (conj_away hz))
  have he := hU.eqOn_of_preconnected_of_frequently_eq hV (away_preconnected T) h1 hf
  intro z hz
  simpa only [mirror,Complex.conj_conj] using he (conj_away (ball_subset_away T hz))

theorem SmoothPiece.conjugate (h : SmoothPiece γ D) :
    SmoothPiece (fun r => conj (γ r)) D := by
  have he : deriv (fun r => conj (γ r)) = fun r => conj (deriv γ r) :=
    deriv.star' (f := γ)
  refine ⟨h.nonneg,Complex.continuous_conj.comp_continuousOn h.cont,
    fun r hr => (h.diff r hr).hasDerivAt.star.differentiableAt,?_,?_⟩
  · rw [he]
    exact Complex.continuous_conj.comp_continuousOn h.smooth
  · intro r hr
    rw [he,Complex.norm_conj]
    exact h.speed r hr

theorem farthest_conj (hU : ∀ w ∈ ball (0:ℂ) 1, U (conj w) = conj (U w))
    {z : ℂ} (hz : ‖z‖ < 1) : farthest U (conj z) = farthest U z := by
  rw [farthest,farthest,hU _ (mem_ball_zero_iff.mpr hz), ← map_sub,Complex.norm_conj,
    Complex.norm_conj]

def HalfPath.conjugate {a : ℂ} (p : HalfPath κ U a)
    (hU : ∀ w ∈ ball (0:ℂ) 1, U (conj w) = conj (U w)) : HalfPath κ U (conj a) where
  edge := fun r => conj (p.edge r)
  pole := fun r => conj (p.pole r)
  start := congrArg conj p.start
  join := congrArg conj p.join
  zero := by simp [p.zero]
  simple := by
    change deriv (fun r => star (p.pole r)) 0 ≠ 0
    rw [deriv.star]
    exact star_ne_zero.mpr p.simple
  nonzero := fun r hr => by simpa using p.nonzero r hr
  edge_smooth := p.edge_smooth.imp fun _ h => h.conjugate
  pole_smooth := p.pole_smooth.imp fun _ h => h.conjugate
  edge_radius := by simpa using p.edge_radius
  edge_gap := by
    obtain ⟨c,hc,hs⟩ := p.edge_radius
    obtain ⟨δ,hδ,hb⟩ := p.edge_gap
    refine ⟨δ,hδ,?_⟩
    intro r hr
    rw [farthest_conj hU ((hs _ hr).trans_lt (sub_lt_self _ (mul_pos hc hr.1)))]
    exact hb r hr
  pole_radius := by simpa using p.pole_radius
  pole_gap := by
    obtain ⟨c,hc,hb⟩ := p.pole_gap
    refine ⟨c,hc,?_⟩
    intro r hr
    rw [farthest_conj hU (p.pole_radius r (Ioo_subset_Icc_self hr)),Complex.norm_conj]
    exact hb r hr

theorem exteriorPath_of_half (hκ : 0 < κ) (hx : DiskGeometry T d X)
    (hu : ExteriorMap L κ T d X U)
    (hr : ∀ w ∈ ball (0:ℂ) 1, X (conj w) = conj (X w))
    (p : HalfPath κ U (circleMap 0 1 (-T))) : ExteriorPath κ T U := by
  have ps := p.conjugate (exterior_reflection hx hu hr)
  rw [conj_circleMap_zero,neg_neg] at ps
  exact exteriorPath_of_halves hκ hx hu p ps

end TetrationEnergy.Single.Contour
