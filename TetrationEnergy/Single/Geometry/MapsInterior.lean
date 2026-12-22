import TetrationEnergy.Single.Geometry.MapsCoordinate

/-! Construction of the first physical chart and removal of the two
corner discontinuities of its logarithmic expression. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {L T : ℝ} {σ : ℂ → ℂ} {w : ℂ}

def fill (T : ℝ) (p q : ℂ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = a T then p else if w = b T then q else F w

theorem fill_eq (p q : ℂ) (F : ℂ → ℂ) (hw : w ∈ away T) : fill T p q F w = F w := by
  rw [fill, if_neg (fun e => hw.2 (Or.inl e)), if_neg (fun e : w = b T => hw.2 (Or.inr e))]

theorem fill_eventually (p q : ℂ) (F : ℂ → ℂ) (hw : w ∈ away T) :
    fill T p q F =ᶠ[𝓝 w] F := by
  have ha : w ≠ a T := fun e => hw.2 (Or.inl e)
  have hb : w ≠ b T := fun e => hw.2 (Or.inr e)
  filter_upwards [continuousAt_id.eventually_ne ha, continuousAt_id.eventually_ne hb]
    with z hz hz'
  exact (if_neg hz).trans (if_neg hz')

theorem zero_away (T : ℝ) : (0:ℂ) ∈ away T := ball_subset_away T (mem_ball_self zero_lt_one)

theorem continuous_closed {F : ℂ → ℂ}
    (ha : Tendsto F (𝓝[away T] (a T)) (𝓝 (F (a T))))
    (hb : Tendsto F (𝓝[away T] (b T)) (𝓝 (F (b T))))
    (hc : ∀ w ∈ away T, ContinuousAt F w) :
    ContinuousOn F (closedBall (0:ℂ) 1) := by
  intro w hw
  have hs : away T = (closedBall (0:ℂ) 1 \ {a T}) \ {b T} := by
    ext z
    simp [away, corners, a, b, and_assoc]
  rw [← continuousWithinAt_sdiff_singleton (y := a T),
    ← continuousWithinAt_sdiff_singleton (y := b T), ← hs]
  by_cases h : w ∈ corners T
  · rcases h with h|h
    · rw [h]
      exact ha
    rw [mem_singleton_iff.mp h]
    exact hb
  exact (hc _ ⟨hw,h⟩).continuousWithinAt

/-- Inner chart at the origin. -/
def X (L T : ℝ) (σ : ℂ → ℂ) :=
  fill T (Fixed.P L) (conj (Fixed.P L)) ((Fixed.J₀ L ∘ σ) ∘ liftX T)

theorem X_eq (L : ℝ) (σ : ℂ → ℂ) (hw : w ∈ away T) :
    X L T σ w = Fixed.J₀ L (σ (liftX T w)) := fill_eq _ _ _ hw

theorem X_eventually (L : ℝ) (σ : ℂ → ℂ) (hw : w ∈ away T) :
    X L T σ =ᶠ[𝓝 w] ((Fixed.J₀ L ∘ σ) ∘ liftX T) := fill_eventually _ _ _ hw

namespace Extension
variable (e : Extension L T σ)
include e

theorem X_zero : X L T σ 0 = 0 := by
  rw [X_eq L σ (zero_away T), liftX_zero e.angle, e.center, e.certificate.maps_zero]

theorem X_reflect (hw : w ∈ away T) : X L T σ (conj w) = conj (X L T σ w) := by
  rw [X_eq L σ (Contour.conj_away hw), X_eq L σ hw, liftX_reflect e.angle hw,
    e.reflect _ (slabX (liftX_away e.angle hw)), J_reflect]

theorem X_left : Tendsto (X L T σ) (𝓝[away T] (a T)) (𝓝 (X L T σ (a T))) := by
  have h : Tendsto (liftX T) (𝓝[away T] (a T)) (leftEnd T) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · simpa [Function.comp_def, liftX] using! logParam_left e.angle
    filter_upwards [self_mem_nhdsWithin] with w hw using slabX (liftX_away e.angle hw)
  rw [show X L T σ (a T) = Fixed.P L by simp [X,fill]]
  apply (J_left L (f := σ ∘ liftX T) (e.left_re.comp h)).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw using (X_eq L σ hw).symm

theorem X_right : Tendsto (X L T σ) (𝓝[away T] (b T)) (𝓝 (X L T σ (b T))) := by
  have h : Tendsto (liftX T) (𝓝[away T] (b T)) (rightEnd T) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · simpa [Function.comp_def, liftX] using! logParam_right e.angle
    filter_upwards [self_mem_nhdsWithin] with w hw using slabX (liftX_away e.angle hw)
  rw [show X L T σ (b T) = conj (Fixed.P L) by simp [X,fill,(a_ne_b e.angle).symm]]
  apply (J_right L (f := σ ∘ liftX T) (e.right_re.comp h)).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw using (X_eq L σ hw).symm

end Extension

namespace Ordered
variable (g : Ordered L T σ)
include g

theorem X_analytic (hw : w ∈ away T) : AnalyticAt ℂ (X L T σ) w := by
  have h := liftX_away g.angle hw
  exact ((g.physical_analytic (slabX h) (g.regularX h)).comp
    (liftX_analytic g.angle hw)).congr (X_eventually L σ hw).symm

theorem X_regular (hw : w ∈ away T) : deriv (X L T σ) w ≠ 0 := by
  have h := liftX_away g.angle hw
  rw [(X_eventually L σ hw).deriv_eq,
    deriv_comp _ (g.physical_analytic (slabX h) (g.regularX h)).differentiableAt
      (liftX_analytic g.angle hw).differentiableAt]
  exact mul_ne_zero (g.physical_regular (slabX h) (g.regularX h)) (liftX_regular g.angle hw)

theorem X_continuous : ContinuousOn (X L T σ) (closedBall (0:ℂ) 1) :=
  continuous_closed g.X_left g.X_right fun _ hw => (g.X_analytic hw).continuousAt

end Ordered
end TetrationEnergy.Single.Maps
