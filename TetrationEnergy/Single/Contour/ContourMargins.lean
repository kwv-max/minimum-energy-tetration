import TetrationEnergy.Single.Contour.ContourAngular
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# From scalar chart margins to the contour estimates

The endpoint pieces need a linear radial margin, a fixed distance margin
and bounded speed. The pole pieces are handled separately. We check the
two end values t = 0 and t = 1 only and interpolate on the real segment.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Topology Metric MeasureTheory Real
variable {V U X : ℂ → ℂ} {γ : ℝ → ℂ} {z : ℂ}
variable {L κ T d c p D B R : ℝ}

/-- The only distances entering the scalar chart conditions. -/
def farthest (U : ℂ → ℂ) (z : ℂ) : ℝ := max ‖U z‖ ‖U z - z‖

theorem farthest_nonneg (U : ℂ → ℂ) (z : ℂ) : 0 ≤ farthest U z :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem segment_bound (U : ℂ → ℂ) (z : ℂ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖U z - t*z‖ ≤ farthest U z := by
  calc
    _ = ‖((1-t:ℝ):ℂ)*U z + (t:ℂ)*(U z-z)‖ := by push_cast; ring_nf
    _ ≤ ‖((1-t:ℝ):ℂ)*U z‖ + ‖(t:ℂ)*(U z-z)‖ := norm_add_le _ _
    _ ≤ (1-t)*farthest U z + t*farthest U z := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
    _ = _ := by ring

/-- At least one angular factor stays at distance sin(T) or greater. -/
theorem factor_radial (hT : T ∈ Ioo (0:ℝ) π) (hz : ‖z‖ ≤ 1) :
    sin T * (1-‖z‖) ≤ ‖diskFactor T z‖ := by
  let a := circleMap 0 1 T
  let b := circleMap 0 1 (-T)
  have ha : 1-‖z‖ ≤ ‖z-a‖ := by
    rw [norm_sub_rev]
    simpa only [a,norm_circleMap_zero,abs_one] using norm_sub_norm_le a z
  have hb : 1-‖z‖ ≤ ‖z-b‖ := by
    rw [norm_sub_rev]
    simpa only [b,norm_circleMap_zero,abs_one] using norm_sub_norm_le b z
  have hm : 2*sin T ≤ ‖z-a‖ + ‖z-b‖ := by
    calc
      _ = (a-b).im := by simp [a,b,circleMap_zero_im]; ring
      _ ≤ ‖a-b‖ := Complex.im_le_norm _
      _ ≤ _ := by
        have h := dist_triangle a z b
        rw [dist_comm a z,dist_eq_norm,dist_eq_norm,dist_eq_norm] at h
        exact h
  have hp := (sin_pos_of_pos_of_lt_pi hT.1 hT.2).le
  rw [diskFactor,norm_mul]
  rcases le_total ‖z-a‖ ‖z-b‖ with h|h
  · rw [mul_comm (sin T)]
    exact mul_le_mul ha (show sin T ≤ ‖z-b‖ by linarith) hp (norm_nonneg _)
  · exact mul_le_mul (show sin T ≤ ‖z-a‖ by linarith) hb (sub_nonneg.mpr hz) (norm_nonneg _)

theorem inverse_radial (hT : T ∈ Ioo (0:ℝ) π)
    (hv : CornerControl T p (fun z => (V z)⁻¹)) (hp : p ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ z : ℂ, ‖z‖ ≤ 1-s →
      ∀ ρ ∈ Icc (1/2:ℝ) 1, ‖(V (ρ*z))⁻¹‖ ≤ C * s^p := by
  obtain ⟨C,hC,hb⟩ := hv.bound
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  refine ⟨C * (sin T)^p,by positivity,?_⟩
  intro s hpos z hz ρ hρ
  have h0 : 0 ≤ ρ := by linarith [hρ.1]
  have h1 : ‖(ρ:ℂ)*z‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) hρ.2
  have hi : ‖(ρ:ℂ)*z‖ < 1 := by linarith
  have hw := ball_subset_away T (mem_ball_zero_iff.mpr hi)
  rw [mul_assoc, ← Real.mul_rpow hs.le hpos.le]
  refine (hb _ hw).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (mul_pos hs hpos) ?_ hp) hC.le)
  exact (mul_le_mul_of_nonneg_left (show s ≤ 1-‖(ρ:ℂ)*z‖ by linarith) hs.le).trans
    (factor_radial hT hi.le)

/-- Bounded-speed smooth piece, with no derivative condition at the ends. -/
structure SmoothPiece (γ : ℝ → ℂ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  cont : ContinuousOn γ (Icc 0 1)
  diff : ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ γ r
  smooth : ContinuousOn (deriv γ) (Ioo 0 1)
  speed : ∀ r ∈ Ioo (0:ℝ) 1, ‖deriv γ r‖ ≤ D

theorem unit_power (hp : -1 < p) (B : ℝ) :
    IntegrableOn (fun r : ℝ => B * r^p) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul B)

theorem smooth_piece_maps (hc : ContinuousOn γ (Icc 0 1))
    (h : ∀ r ∈ Ioo (0:ℝ) 1, ‖γ r‖ < 1) :
    MapsTo γ (Icc 0 1) (closedBall 0 1) := by
  have hm : MapsTo γ (Ioo 0 1) (ball 0 1) :=
    fun r hr => mem_ball_zero_iff.mpr (h r hr)
  have he := hm.closure_of_continuousOn (by rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)])
  rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 1),closure_ball _ one_ne_zero] at he

/-- A bounded-speed piece can be a corner or a compact piece. The
uniform radial domination follows from the exterior corner exponent. -/
theorem corner_chain {δ : ℝ} (hκ : 0 < κ) (hx : DiskGeometry T d X)
    (hu : ExteriorMap L κ T d X U) (hγ : SmoothPiece γ D) (hc : 0 < c)
    (hδ : 0 < δ)
    (hr : ∀ r ∈ Ioo (0:ℝ) 1, ‖γ r‖ ≤ 1-c*r)
    (hg : ∀ r ∈ Ioo (0:ℝ) 1, farthest U (γ r) ≤ κ-δ) :
    Chain κ U (exteriorDen T U) (γ 0) (γ 1) := by
  obtain ⟨C,hC,hb⟩ := inverse_radial hx.angle hu.reciprocal (by linarith [hu.exponent])
  let M := D * (C * c^(1/2-d))
  have hD := hγ.nonneg
  have hp : 0 ≤ M := by unfold M; positivity
  have hd (r : ℝ) (hr' : r ∈ Ioo (0:ℝ) 1) : ‖γ r‖ < 1 :=
    (hr _ hr').trans_lt (sub_lt_self _ (mul_pos hc hr'.1))
  have hm (ρ : ℝ) (hρ : ρ ∈ Icc (1/2:ℝ) 1) (r : ℝ) (hr' : r ∈ Ioo (0:ℝ) 1) :
      ‖deriv γ r / exteriorDen T U (ρ*γ r)‖ ≤ M * r^(1/2-d) := by
    have hs := hb _ (mul_pos hc hr'.1) _ (hr _ hr') _ hρ
    rw [Real.mul_rpow hc.le hr'.1.le] at hs
    rw [div_eq_mul_inv,norm_mul]
    exact (mul_le_mul (hγ.speed _ hr') hs (norm_nonneg _) hD).trans_eq (by unfold M; ring)
  have hreg : Regular (exteriorDen T U) γ 0 1 := by
    refine ⟨zero_le_one,hγ.cont,smooth_piece_maps hγ.cont hd,hγ.diff,hγ.smooth,
      fun r hr' => hu.den_ne (ball_subset_away T (mem_ball_zero_iff.mpr (hd r hr'))),?_⟩
    exact ⟨_,unit_power (by linarith [hx.exponent] : -1 < 1/2-d) M,hm⟩
  have hlo := (farthest_nonneg _ _).trans (hg (1/2) (by norm_num))
  refine Chain.corner (a := 3/2-d) (c := c) (q := (κ-δ)/κ) (D := M)
    ⟨hreg,by linarith [hx.exponent],hc,div_nonneg hlo hκ.le,
      (div_lt_one hκ).mpr (sub_lt_self κ hδ),hp,hr,?_,?_⟩
  · intro r hr' t ht
    rw [mul_div_cancel₀ _ hκ.ne']
    exact (segment_bound U _ t ht).trans (hg _ hr')
  · intro r hr'
    simpa only [Complex.ofReal_one, one_mul,show (3/2:ℝ)-d-1 = 1/2-d by ring]
      using hm 1 (by norm_num) r hr'

end TetrationEnergy.Single.Contour
