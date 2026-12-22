import TetrationEnergy.Single.Welding.WeldAnchor
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Holomorphy of the anchored formula. The bound for the derivative
uses a compact neighborhood of a single seam point and an explicit
lower bound on the real part outside it. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Metric Complex MeasureTheory Filter Topology Fixed
open scoped Real

variable {L e h0 x y : ℝ} {u : Cb} {b : Box} {z : ℂ}

def offset (u : Cb) (x t : ℝ) (z : ℂ) := flip (t-x) (path u t-z)

def kernelNorm (z : ℂ) := ‖(exp z-1)⁻¹‖

theorem kernelNorm_cont (hz : safe z) : ContinuousAt kernelNorm z :=
  ((Complex.continuous_exp.continuousAt.sub continuousAt_const).inv₀ hz.exp_ne).norm

theorem kernelNorm_bound {a : ℝ} (ha : 0 < a) (hz : a ≤ z.re) : kernelNorm z ≤ a⁻¹ := by
  rw [kernelNorm,norm_inv]
  apply inv_anti₀ ha
  have hh := norm_sub_norm_le (exp z) 1
  rw [norm_exp,norm_one] at hh
  linarith [Real.add_one_le_exp z.re]

theorem kernel_near (he : |e| = 1) (hz : between e (path u x - z)) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ w in 𝓝 z,
      ∀ t ∈ ball x r, between e (path u t - w) ∧
        safe (offset u x t w) ∧ kernelNorm (offset u x t w) ≤ C := by
  let f (p : ℝ × ℂ) := path u p.1 - p.2
  let C := 1 + kernelNorm (f (x,z)) + kernelNorm (-f (x,z))
  have hc : 0 < C ∧ kernelNorm (f (x,z)) < C ∧ kernelNorm (-f (x,z)) < C := by
    unfold C kernelNorm
    refine ⟨by positivity,?_,?_⟩ <;> linarith [norm_nonneg (exp (f (x,z))-1)⁻¹,
      norm_nonneg (exp (-f (x,z))-1)⁻¹]
  have hf : Continuous f := ((path_cont u).comp continuous_fst).sub continuous_snd
  have h₁ : ∀ᶠ p in 𝓝 (x,z), between e (f p) :=
    hf.continuousAt.eventually ((between.open_set e).eventually_mem hz)
  have h₂ : ∀ᶠ p in 𝓝 (x,z), kernelNorm (f p) < C :=
    (hf.tendsto (x,z)).eventually ((kernelNorm_cont (hz.safe he)).eventually
      (gt_mem_nhds hc.2.1))
  have h₃ : ∀ᶠ p in 𝓝 (x,z), kernelNorm (-f p) < C :=
    (hf.neg.tendsto (x,z)).eventually
      ((kernelNorm_cont (hz.neg.safe (by rwa [abs_neg]))).eventually (gt_mem_nhds hc.2.2))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  refine ⟨C,hc.1,r,hr,?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  intro t ht
  have hh := hr' (y := (t,w)) (by rw [Prod.dist_eq]; exact max_lt ht hw)
  refine ⟨hh.1,?_⟩
  unfold offset flip
  split
  · exact ⟨hh.1.safe he,hh.2.1.le⟩
  · exact ⟨hh.1.neg.safe (by rwa [abs_neg]),hh.2.2.le⟩

theorem offset_base (hu : mapsBox b u) (x y t : ℝ) :
    b.a * |t-x| ≤ (offset u x t (atFiber u x y)).re := by
  have hh := jump_re hu x y (t-x)
  rw [jump,add_sub_cancel] at hh
  rw [offset,atFiber,sub_sub_eq_add_sub,add_sub_right_comm]
  exact hh

theorem kernel_control (hu : mapsBox b u) (he : |e| = 1) (hy : e*y ∈ Ioo 0 (2*π)) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (atFiber u x y),
      ∀ t : ℝ, safe (offset u x t w) ∧ kernelNorm (offset u x t w) ≤ C := by
  have hz : between e (path u x - atFiber u x y) := by simpa [between,atFiber] using hy
  obtain ⟨C,hC,r,hr,hh⟩ := kernel_near he hz
  have hb := b.pos
  have hp : 0 < b.a*r/2 := by positivity
  refine ⟨max C (b.a*r/2)⁻¹,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hh,ball_mem_nhds (atFiber u x y) hp] with w hw hdist
  intro t
  by_cases ht : t ∈ ball x r
  · obtain ⟨_,hs,hb'⟩ := hw t ht
    exact ⟨hs,hb'.trans (le_max_left _ _)⟩
  rw [mem_ball,Real.dist_eq,not_lt] at ht
  have hd : ‖offset u x t (atFiber u x y) - offset u x t w‖ < b.a*r/2 := by
    rw [offset,offset,flip_sub,norm_flip,sub_sub_sub_cancel_left]
    exact (dist_eq_norm w (atFiber u x y)) ▸ mem_ball.mp hdist
  have hp' : b.a*r/2 ≤ (offset u x t w).re := by
    have heq := (re_le_norm _).trans_lt hd
    rw [sub_re] at heq
    linarith [offset_base hu x y t,mul_le_mul_of_nonneg_left ht hb.le]
  exact ⟨slit_kernel (hp.trans_le hp'), (kernelNorm_bound hp hp').trans (le_max_right _ _)⟩

def anchorD (L : ℝ) (u : Cb) (x : ℝ) (z : ℂ) (t : ℝ) :=
  (Jprime L t:ℂ)*flip (t-x) ((exp (offset u x t z)-1)⁻¹)

theorem anchored_deriv {t : ℝ} (hz : safe (offset u x t z)) :
    HasDerivAt (fun w => anchored L u x w t) (anchorD L u x z t) z := by
  have hd : HasDerivAt (fun w => offset u x t w) (-(flip (t-x) 1)) z := by
    unfold offset flip
    split
    · exact (hasDerivAt_id' z).const_sub _
    · exact ((hasDerivAt_id' z).const_sub _).neg
  have hh := (((hz.deriv.comp z hd).const_mul (Jprime L t:ℂ)).const_sub
    (linearTerm L u x t / 2))
  change HasDerivAt (fun w => linearTerm L u x t / 2 - (Jprime L t:ℂ)*K (offset u x t w)) _ _
  convert! hh using 1
  unfold anchorD flip
  split <;> ring

theorem offset_meas (u : Cb) (x : ℝ) (z : ℂ) :
    Measurable (fun t => offset u x t z) := by
  have hm := ((path_cont u).sub (continuous_const (y := z))).measurable
  exact hm.ite (measurableSet_le measurable_const (measurable_id.sub measurable_const)) hm.neg

theorem anchorD_meas (h : Certificate L) (u : Cb) (x : ℝ) (z : ℂ) :
    Measurable (anchorD L u x z) := by
  have hm := ((Complex.measurable_exp.comp (offset_meas u x z)).sub
    (measurable_const (a := (1:ℂ)))).inv
  exact (Complex.continuous_ofReal.comp h.Jprime_continuous).measurable.mul
    (hm.ite (measurableSet_le measurable_const (measurable_id.sub measurable_const)) hm.neg)

theorem anchored_meas (h : Certificate L) (hu : mapsBox b u) (x : ℝ) (z : ℂ) :
    AEStronglyMeasurable (anchored L u x z) volume := by
  have hm := Complex.measurable_log.comp ((measurable_const (a := (1:ℂ))).sub
    (Complex.measurable_exp.comp (offset_meas u x z).neg))
  exact ((linear_int h hu x).div_const 2).1.sub
    ((Complex.continuous_ofReal.comp h.Jprime_continuous).measurable.mul hm).aestronglyMeasurable

theorem localH_diff (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1)
    (hy : e*y ∈ Ioo 0 (2*π)) (h0 x : ℝ) :
    DifferentiableAt ℂ (localH L h0 e u x) (atFiber u x y) := by
  obtain ⟨C,_,hc⟩ := kernel_control hu he hy x
  let S := {w : ℂ | ∀ t : ℝ, safe (offset u x t w) ∧ kernelNorm (offset u x t w) ≤ C}
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := anchorD L u x)
    (show S ∈ 𝓝 (atFiber u x y) from hc) (Eventually.of_forall (anchored_meas h hu x))
    (anchored_int h hu x y) (anchorD_meas h u x _).aestronglyMeasurable
    (ae_of_all _ fun t w hw => by
      rw [anchorD,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_flip]
      exact mul_le_mul_of_nonneg_left (hw t).2 (abs_nonneg _))
    (h.Jprime_mass.1.abs.mul_const C)
    (ae_of_all _ fun t w hw => anchored_deriv (hw t).1)
  have hh := hi.2.differentiableAt
  unfold localH scale edge
  fun_prop

end TetrationEnergy.Single.Weld
