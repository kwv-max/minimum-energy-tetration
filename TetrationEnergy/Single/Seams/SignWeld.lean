import TetrationEnergy.Single.Seams.SignWeldPair
import TetrationEnergy.Single.Warp.WarpHorizontal

/-!
# The sign theorem for the welded chart

The vertical displacement is arbitrary. In particular the sign holds
directly on the seam, without taking a boundary limit. The graph estimate
A3 and the monotonicity assertions A4 and A5 use this same theorem.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed Warp
open scoped Real ComplexConjugate
variable {L x y c l r R : ℝ} {u : Cb} {z : ℂ} {χ σ : ℂ → ℂ}

namespace Solves

variable (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
include h hu

theorem planeH_pos (hz : 0 < z.re) : 0 < (planeH L (h₀ L) 1 u z).im := by
  have hp : (path u 0).re < (path u (foot u z)).re := by
    rw [path_re_zero,foot,(path_seam hu.1).parameter_spec]
    exact hz
  exact hu.H_pos h ((path_seam hu.1).re_bijective.1.lt_iff_lt.mp hp) _

theorem planeH_neg (hz : z.re < 0) : (planeH L (h₀ L) 1 u z).im < 0 := by
  have hp : (path u (foot u z)).re < (path u 0).re := by
    rw [path_re_zero,foot,(path_seam hu.1).parameter_spec]
    exact hz
  exact hu.H_neg h ((path_seam hu.1).re_bijective.1.lt_iff_lt.mp hp) _

theorem planeH_zero (hz : z.re = 0) : (planeH L (h₀ L) 1 u z).im = 0 := by
  have he : foot u z = 0 := by
    rw [foot,hz]
    simpa only [path_re_zero] using (path_seam hu.1).parameter_left 0
  have hh := congrArg Complex.im (hu.H_reflect h abs_one (outer_bounds h) 0 (depth u z))
  rw [neg_zero,conj_im] at hh
  rw [planeH,he]
  linarith only [hh]

theorem planeH_width (z : ℂ) : |(planeH L (h₀ L) 1 u z).im| < π/2 :=
  ((H_im h hu.1 abs_one _ _).trans (outer_bounds h).sides).trans_lt
    (by change 0.132 < π/2; linarith only [Real.pi_gt_three])

theorem expH_pos (hz : 0 < z.re) : 0 < (exp (planeH L (h₀ L) 1 u z)).im := by
  rw [exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (hu.planeH_pos h hz)
    ((abs_lt.mp (hu.planeH_width h z)).2.trans (half_lt_self Real.pi_pos)))

theorem expH_neg (hz : z.re < 0) : (exp (planeH L (h₀ L) 1 u z)).im < 0 := by
  rw [exp_im]
  have hi := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (hu.planeH_neg h hz))
    (by linarith only [(abs_lt.mp (hu.planeH_width h z)).1,Real.pi_pos])
  rw [Real.sin_neg] at hi
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_pos.mp hi)

theorem expH_re (z : ℂ) : 0 < (exp (planeH L (h₀ L) 1 u z)).re := by
  rw [exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hu.planeH_width h z)))

theorem vector_im_neg (hz : 0 < z.re) : (vector L (h₀ L) 1 u z).im < 0 := by
  rw [vector,exp_im,neg_im,Real.sin_neg]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos
    (Real.sin_pos_of_pos_of_lt_pi (hu.planeH_pos h hz)
      ((abs_lt.mp (hu.planeH_width h z)).2.trans (half_lt_self Real.pi_pos))))

theorem path_im_increasing : StrictMonoOn (fun x => (path u x).im) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_im.comp (path_cont u)).continuousOn
  rw [interior_Ici]
  intro t ht
  change 0 < deriv (fun s => (path u s).im) t
  rw [(path_im_deriv u t).deriv]
  have hp := hu.expH_pos h (path_re_pos hu.1 ht)
  have hh := planeH_at hu.1 L (h₀ L) 1 t 0
  rw [← step,hu.2,atFiber,ofReal_zero,zero_mul,sub_zero] at hh
  rwa [hh] at hp

/-- A3, including any vertical translation of the graph. -/
theorem tau_ge (c x : ℝ) :
    move c (bottom (path u)) 0 ≤ move c (bottom (path u)) x := by
  have hs (t : ℝ) : (path u 0).im ≤ (path u t).im := by
    rcases le_total 0 t with ht | ht
    · exact hu.path_im_increasing h |>.monotoneOn self_mem_Ici ht ht
    · have hp := neg_nonneg.mpr ht
      have hh := (hu.path_im_increasing h).monotoneOn self_mem_Ici hp hp
      rwa [hu.path_neg h,neg_im,conj_im,neg_neg] at hh
  have hz : parameter (path u) 0 = 0 := by
    simpa only [path_re_zero] using (path_seam hu.1).parameter_left 0
  rw [move,move,bottom,bottom,hz]
  gcongr
  exact hs _

/-- A4, on any central interval where the horizontal image curve is
represented by the primitive of the welded vector field. -/
theorem profile_antitone (m : Horizontal l r σ) (hy : y ∈ Ioo l r)
    (hz : horizontal σ y 0 = 0)
    (hv : ∀ s ∈ Ioo 0 R, deriv σ (source σ s y) =
      translate c (vector L (h₀ L) 1 u) (source σ s y)) :
    StrictAntiOn (fun s => profile σ s y) (Icc 0 R) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (m.graph_continuous (Ioo_subset_Icc_self hy)).continuousOn
  rw [interior_Icc]
  intro s hs
  have hp : 0 < abscissa σ s y := by
    apply (m.row_mono_open hy).lt_iff_lt.mp
    rw [hz,m.abscissa_spec s (Ioo_subset_Icc_self hy)]
    exact hs.1
  rw [(m.profile_slope s hy).hasDerivAt.deriv]
  apply div_neg_of_neg_of_pos _ (m.positive _ (point_flat.mpr hy))
  rw [hv _ hs,translate]
  apply hu.vector_im_neg h
  simpa [source] using hp

/-- On a horizontal line of the inverse strip, Re χ is increasing.
Its imaginary part is strictly increasing on the right and strictly
decreasing on the left. -/
theorem inverse_row (ha : ∀ t, AnalyticAt ℂ χ (point t y))
    (hd : ∀ t, deriv χ (point t y) =
      exp (translate c (planeH L (h₀ L) 1 u) (χ (point t y))))
    (hz : (χ (point 0 y)).re = 0) :
    StrictMono (fun t => (χ (point t y)).re) ∧
    StrictMonoOn (fun t => (χ (point t y)).im) (Ici 0) ∧
    StrictAntiOn (fun t => (χ (point t y)).im) (Iic 0) := by
  have hr : StrictMono (fun t => (χ (point t y)).re) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(horizontal_re (ha t).hasStrictDerivAt).hasDerivAt.deriv,hd]
    exact hu.expH_re h _
  have hi : Continuous (fun t => (χ (point t y)).im) :=
    continuous_iff_continuousAt.mpr fun t =>
      (horizontal_im (ha t).hasStrictDerivAt).hasDerivAt.continuousAt
  refine ⟨hr,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) hi.continuousOn
    rw [interior_Ici]
    intro t ht
    rw [(horizontal_im (ha t).hasStrictDerivAt).hasDerivAt.deriv,hd,translate]
    apply hu.expH_pos h
    simpa [hz] using (hr (show 0 < t from ht))
  · apply strictAntiOn_of_deriv_neg (convex_Iic _) hi.continuousOn
    rw [interior_Iic]
    intro t ht
    rw [(horizontal_im (ha t).hasStrictDerivAt).hasDerivAt.deriv,hd,translate]
    apply hu.expH_neg h
    simpa [hz] using (hr (show t < 0 from ht))

/-- A5. The pole arc remains strictly above the middle horizontal line. -/
theorem pole_height (ha : AnalyticOnNhd ℂ χ (flat (θ L) (2*π)))
    (hd : ∀ w ∈ flat (θ L) (2*π), deriv χ w =
      exp (translate c (planeH L (h₀ L) 1 u) (χ w)))
    (hz : χ (point 0 π) = point 0 π) (hx : 0 < x) :
    π < (χ (point (-x) π)).im := by
  have hp : π ∈ Ioo (θ L) (2*π) := ⟨by linarith only [h.theta.2,Real.pi_gt_three],
    by linarith only [Real.pi_pos]⟩
  have hh := (hu.inverse_row h (y := π) (fun t => ha _ (point_flat.mpr hp))
    (fun t => hd _ (point_flat.mpr hp)) (by simp [hz])).2.2
  have hn := neg_neg_of_pos hx
  simpa only [hz,point_im] using hh hn.le self_mem_Iic hn

end Solves
end TetrationEnergy.Single.Weld
