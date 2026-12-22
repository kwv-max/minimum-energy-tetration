import TetrationEnergy.Single.Warp.WarpPrimitiveBox
import TetrationEnergy.Single.Welding.WeldGraph

/-! Pull a continuous holomorphic differential F(z) dz back to the
parametrized strip. Its two coefficients are continuous on all fibers,
but only differentiated in the open strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld.Primitive
open Set Complex MeasureTheory
open scoped Real

variable {b : Box} {u : Cb} {e x y r s : ℝ} {F : ℂ → ℂ}

def spot (u : Cb) (e x r : ℝ) := atFiber u x (e*r)

def direction (e : ℝ) : ℂ := -(e:ℂ) * I

def across (u : Cb) (e : ℝ) (F : ℂ → ℂ) (x r : ℝ) :=
  F (spot u e x r) * exp (u x)

def along (u : Cb) (e : ℝ) (F : ℂ → ℂ) (x r : ℝ) :=
  F (spot u e x r) * direction e

def mixed (u : Cb) (e : ℝ) (F : ℂ → ℂ) (x r : ℝ) :=
  deriv F (spot u e x r) * exp (u x) * direction e

theorem orient (he : |e| = 1) (r : ℝ) : e*(e*r) = r := by
  have hs := congrArg (fun t : ℝ => t^2) he
  simp only [sq_abs,one_pow] at hs
  rw [← mul_assoc,← sq,hs,one_mul]

theorem spot_recover (hu : mapsBox b u) (he : |e| = 1) (z : ℂ) :
    spot u e (foot u z) (e*depth u z) = z := by rw [spot,orient he,recover hu]

theorem spot_mem (hu : mapsBox b u) (he : |e| = 1)
    (x : ℝ) (hr : r ∈ Ioo 0 (2*π)) : spot u e x r ∈ domain u e :=
  atFiber_domain hu x (by rwa [orient he])

theorem spot_continuous (u : Cb) (e : ℝ) : Continuous (spot u e).uncurry := by
  unfold Function.uncurry spot atFiber
  have := path_cont u
  fun_prop

theorem spot_horizontal (u : Cb) (e x r : ℝ) :
    HasDerivAt (fun t => spot u e t r) (exp (u x)) x :=
  (path_deriv u x).sub_const _

theorem spot_vertical (u : Cb) (e x r : ℝ) :
    HasDerivAt (spot u e x) (direction e) r := by
  have h := ((((hasDerivAt_id' r).const_mul e).ofReal_comp).mul_const I).const_sub (path u x)
  simpa only [direction,mul_one,neg_mul] using! h

theorem across_continuous (u : Cb) (e : ℝ) (hc : Continuous F) :
    Continuous (across u e F).uncurry :=
  (hc.comp (spot_continuous u e)).mul (u.continuous.cexp.comp continuous_fst)

theorem along_continuous (u : Cb) (e : ℝ) (hc : Continuous F) :
    Continuous (along u e F).uncurry :=
  (hc.comp (spot_continuous u e)).mul continuous_const

theorem mixed_continuous (hu : mapsBox b u) (he : |e| = 1)
    (hd : DifferentiableOn ℂ F (domain u e)) :
    ContinuousOn (mixed u e F).uncurry (univ ×ˢ Ioo 0 (2*π)) := by
  have hf := (hd.analyticOnNhd (domain_open hu e)).deriv.continuousOn
  have hm : MapsTo (spot u e).uncurry (univ ×ˢ Ioo 0 (2*π)) (domain u e) :=
    fun p hp => spot_mem hu he p.1 hp.2
  exact ((hf.comp (spot_continuous u e).continuousOn hm).mul
    (u.continuous.cexp.comp continuous_fst).continuousOn).mul continuousOn_const

theorem across_deriv (hu : mapsBox b u) (he : |e| = 1)
    (hd : DifferentiableOn ℂ F (domain u e)) (x : ℝ) (hr : r ∈ Ioo 0 (2*π)) :
    HasDerivAt (across u e F x) (mixed u e F x r) r := by
  have hf := hd.differentiableAt ((domain_open hu e).mem_nhds (spot_mem hu he x hr))
  rw [mixed,mul_right_comm]
  exact (hf.hasDerivAt.comp r (spot_vertical u e x r)).mul_const _

theorem along_deriv (hu : mapsBox b u) (he : |e| = 1)
    (hd : DifferentiableOn ℂ F (domain u e)) (x : ℝ) (hr : r ∈ Ioo 0 (2*π)) :
    HasDerivAt (fun t => along u e F t r) (mixed u e F x r) x := by
  have hf := hd.differentiableAt ((domain_open hu e).mem_nhds (spot_mem hu he x hr))
  exact (hf.hasDerivAt.comp x (spot_horizontal u e x r)).mul_const _

theorem top_one (h₀ : ∀ x, F (path u x) = exp (-u x)) (e x : ℝ) :
    across u e F x 0 = 1 := by
  simp [across,spot,atFiber,h₀,exp_neg,exp_ne_zero]

theorem across_integral (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    (x y : ℝ) (hr : r ∈ Icc 0 (2*π)) :
    (∫ t in x..y, across u e F t r) = (y:ℂ) - x +
      (verticalIntegral (along u e F) y r - verticalIntegral (along u e F) x r) := by
  have hh := rectangle_closed Real.two_pi_pos (across_continuous u e hc)
    (along_continuous u e hc) (mixed_continuous hu he hd)
    (fun t _ hv => across_deriv hu he hd t hv)
    (fun t _ hv => along_deriv hu he hd t hv) x y hr
  have htop : (∫ t in x..y, across u e F t 0) = (y:ℂ) - x := by
    simp [top_one h₀,Complex.real_smul]
  rw [htop] at hh
  exact sub_eq_iff_eq_add'.mp hh

end TetrationEnergy.Single.Weld.Primitive
