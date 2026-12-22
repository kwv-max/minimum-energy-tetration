import TetrationEnergy.Single.Contour.ContourDiskBounds
import TetrationEnergy.Single.Contour.ContourLift
import TetrationEnergy.Single.Warp.WarpCore
import TetrationEnergy.Single.Fixed.FixedGeometry

/-!
# A disk chart centered at −t+iπ

The affine image of the Cayley map takes 0 to exp(−iφ) in the right
half-plane. Taking a logarithm produces the desired strip. We compute
the first derivative norm and the exact ratio of the second derivative
norm to the first. Their phases are not needed for the bounds.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Metric Topology Real Fixed
open Complex (I)
variable {L t : ℝ} {z : ℂ}

def tilt (L : ℝ) := π * θ L / (2*D L)
def radius (L : ℝ) := (D L/π) * (2*cos (tilt L))
def halfPlane (L : ℝ) (z : ℂ) :=
  (cos (tilt L):ℂ) * ((1+z)/(1-z)) - (sin (tilt L):ℂ)*I
def stripDisk (L t : ℝ) (z : ℂ) :=
  (-(t:ℂ) + ((π+θ L/2:ℝ):ℂ)*I) + ((D L/π:ℝ):ℂ)*Complex.log (halfPlane L z)

theorem D_pos (h : Certificate L) : 0 < D L := by
  rw [D]
  linarith only [h.theta.2,pi_gt_three]

theorem tilt_mem (h : Certificate L) : tilt L ∈ Ioo 0 (π/2) := by
  have hp : 0 < θ L := by linarith only [h.theta.1]
  have hd := D_pos h
  rw [tilt]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    have he : θ L < D L := by rw [D]; linarith only [h.theta.2,pi_gt_three]
    linarith only [mul_lt_mul_of_pos_left he pi_pos]

theorem tilt_cos (h : Certificate L) : 0 < cos (tilt L) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [(tilt_mem h).1,pi_pos],(tilt_mem h).2⟩

theorem tilt_sin (h : Certificate L) : 0 < sin (tilt L) :=
  sin_pos_of_pos_of_lt_pi (tilt_mem h).1 ((tilt_mem h).2.trans (half_lt_self pi_pos))

theorem radius_pos (h : Certificate L) : 0 < radius L :=
  mul_pos (div_pos (D_pos h) pi_pos) (mul_pos zero_lt_two (tilt_cos h))

private theorem den_ne (hz : z ∈ ball (0:ℂ) 1) : 1-z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he] at hz
  simp at hz

theorem halfPlane_pos (h : Certificate L) (hz : z ∈ ball (0:ℂ) 1) :
    0 < (halfPlane L z).re := by
  have hr : ((1+z)/(1-z)).re = (1-‖z‖^2)/‖1-z‖^2 := by
    rw [Complex.div_re,← add_div,Complex.normSq_eq_norm_sq]
    congr 1
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.add_im,
      Complex.sub_im,Complex.one_im]
    ring
  rw [halfPlane,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hr]
  exact mul_pos (tilt_cos h) (div_pos
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by decide : 2 ≠ 0)))
    (sq_pos_of_pos (norm_pos_iff.mpr (den_ne hz))))

theorem stripDisk_maps (h : Certificate L) (t : ℝ) (hz : z ∈ ball (0:ℂ) 1) :
    stripDisk L t z ∈ Warp.flat (θ L) (2*π) := by
  have hp := div_pos (D_pos h) pi_pos
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (halfPlane_pos h hz)))
  have hd : D L/π * (π/2) = D L/2 := by field_simp
  have hl := mul_lt_mul_of_pos_left ha.1 hp
  have hr := mul_lt_mul_of_pos_left ha.2 hp
  rw [D] at hd hl hr
  change θ L < (stripDisk L t z).im ∧ (stripDisk L t z).im < _
  rw [stripDisk,D,Complex.add_im,Complex.add_im,Complex.neg_im,Complex.ofReal_im,neg_zero,
    zero_add,Complex.mul_I_im,Complex.ofReal_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.log_im]
  constructor <;> linarith only [hd,hl,hr]

theorem halfPlane_zero (L : ℝ) :
    halfPlane L 0 = Complex.exp ((-((tilt L):ℂ))*I) := by
  rw [Complex.exp_mul_I]
  simp [halfPlane,sub_eq_add_neg]

theorem stripDisk_zero (h : Certificate L) (t : ℝ) : stripDisk L t 0 = axis t := by
  have ht := tilt_mem h
  have hi : (-((tilt L):ℂ)*I).im = -tilt L := by simp
  have he : (D L / π) * tilt L = θ L/2 := by
    have hp := D_pos h
    rw [tilt]; field_simp
  rw [stripDisk,halfPlane_zero,Complex.log_exp (by rw [hi];linarith only [ht.2,pi_pos])
    (by rw [hi];linarith only [ht.1,pi_pos]),axis]
  have he' := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul] at he'
  rw [Complex.ofReal_add]
  linear_combination -I * he'

theorem halfPlane_deriv (L : ℝ) (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt (halfPlane L) (2*(cos (tilt L):ℂ)/(1-z)^2) z := by
  have hi := hasDerivAt_id' z
  have he := (((hi.const_add 1).fun_div (hi.const_sub 1) (den_ne hz)).const_mul
    (cos (tilt L):ℂ)).sub_const ((sin (tilt L):ℂ)*I)
  refine he.congr_deriv ?_
  ring

theorem stripDisk_analytic (h : Certificate L) (t : ℝ) :
    AnalyticOnNhd ℂ (stripDisk L t) (ball 0 1) := by
  intro z hz
  have hp : AnalyticAt ℂ (halfPlane L) z := by
    unfold halfPlane
    fun_prop (disch := exact den_ne hz)
  have hs : halfPlane L z ∈ Complex.slitPlane := Or.inl (halfPlane_pos h hz)
  unfold stripDisk
  exact analyticAt_const.add (analyticAt_const.mul (hp.clog hs))

theorem stripDisk_deriv (h : Certificate L) (t : ℝ) (hz : z ∈ ball (0:ℂ) 1) :
    deriv (stripDisk L t) z = (radius L : ℂ) / ((1-z)^2*halfPlane L z) := by
  have hs : halfPlane L z ∈ Complex.slitPlane := Or.inl (halfPlane_pos h hz)
  have he := (((halfPlane_deriv L hz).clog hs).const_mul ((D L/π:ℝ):ℂ)).const_add
    (-(t:ℂ)+((π+θ L/2:ℝ):ℂ)*I)
  refine he.deriv.trans ?_
  rw [radius,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,div_div]
  ring

theorem stripDisk_first (h : Certificate L) (t : ℝ) :
    ‖deriv (stripDisk L t) 0‖ = radius L := by
  rw [stripDisk_deriv h t (mem_ball_self zero_lt_one),halfPlane_zero]
  simp [Complex.norm_exp,abs_of_pos (radius_pos h)]

theorem stripDisk_second (h : Certificate L) (t : ℝ) :
    ‖deriv (deriv (stripDisk L t)) 0‖ = radius L * (2*sin (tilt L)) := by
  have he : deriv (stripDisk L t) =ᶠ[𝓝 0] fun z => (radius L : ℂ) / ((1-z)^2*halfPlane L z) :=
    mem_of_superset (ball_mem_nhds _ zero_lt_one) fun _ hz => stripDisk_deriv h t hz
  have hz : 1-(0:ℂ) ≠ 0 := by norm_num
  have hn : ‖halfPlane L 0‖ = 1 := by rw [halfPlane_zero]; simp [Complex.norm_exp]
  have hd : (1-(0:ℂ))^2 * halfPlane L 0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hz) (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  have hq : HasDerivAt (fun z => (1-z)^2 * halfPlane L z)
      (2*(sin (tilt L):ℂ)*I) (0:ℂ) := by
    refine ((((hasDerivAt_id' (0:ℂ)).const_sub 1).pow 2).fun_mul
      (halfPlane_deriv L (mem_ball_self zero_lt_one))).congr_deriv ?_
    norm_num [halfPlane]
    ring
  rw [he.deriv_eq,((hasDerivAt_const (0:ℂ) (radius L:ℂ)).fun_div hq hd).deriv]
  simp [hn,-Complex.ofReal_sin,abs_of_pos (radius_pos h),abs_of_pos (tilt_sin h)]

end TetrationEnergy.Single.Contour
