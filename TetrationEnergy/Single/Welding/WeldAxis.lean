import TetrationEnergy.Single.Welding.WeldPhase
import TetrationEnergy.Single.Seams.SignWeld

/-! On the imaginary axis, pairing t with -t reduces the real part
of the solution to a one-sided integral with a monotone phase. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Filter Topology Fixed MeasureTheory
open scoped Real ComplexConjugate

variable {L t a A : ℝ} {u : Cb}

def axial (L : ℝ) (u : Cb) (y : ℝ) : ℝ := (H L (h₀ L) 1 u 0 y).re

def phaseTerm (L : ℝ) (u : Cb) (y t : ℝ) := -Jprime L t * phase (path u t) y

def phaseDensity (L : ℝ) (u : Cb) (y t : ℝ) := -Jprime L t * y + 2*phaseTerm L u y t

theorem path_im_pos (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (ht : 0 < t) :
    0 < (path u t).im := by
  have hh := hu.path_im_increasing h self_mem_Ici ht.le ht
  simpa [path] using hh

theorem path_slant (ha : Slant A u) (ht : 0 ≤ t) :
    (path u t).im ≤ A * (path u t).re := by
  have hh := ha.inc ht
  rw [show path u 0 = 0 by simp [path],sub_zero] at hh
  exact (le_abs_self _).trans hh

theorem path_steep (ha : Steep a u) (ht : 0 ≤ t) :
    a * t ≤ (path u t).re := by
  have hh := ha.inc ht
  rw [show path u 0 = 0 by simp [path],sub_zero,sub_zero] at hh
  exact hh

theorem phaseTerm_eq (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (y : ℝ) (ht : 0 < t) :
    phaseTerm L u y t = -(logTerm L u 0 y t).im ∧
    (logTerm L u 0 y (-t)).im = (logTerm L u 0 y t).im := by
  have hp : path u 0 = 0 := by simp [path]
  have hn : jump u 0 y (-t) = conj (path u t + (y:ℂ)*I) := by
    rw [jump,zero_add,hu.path_neg h,hp,sub_zero,flip,if_neg (not_le.mpr (neg_lt_zero.mpr ht)),
      map_add,map_mul,conj_ofReal,conj_I]
    ring
  have hq : jump u 0 y t = path u t + (y:ℂ)*I := by
    rw [jump,zero_add,hp,sub_zero,flip,if_pos ht.le]
  have hr : 0 < (path u t + (y:ℂ)*I).re := by simpa using path_re_pos hu.1 ht
  simp only [logTerm,phaseTerm,phase,hn,hq,K_conj hr,zero_add,Jprime_odd,mul_im,ofReal_re,
    ofReal_im,zero_mul,add_zero,neg_mul,conj_im,mul_neg,neg_neg,and_self]

theorem phaseTerm_int (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (y : ℝ) :
    IntegrableOn (phaseTerm L u y) (Ioi 0) := by
  refine ((log_int h hu.1 0 y).im.neg.integrableOn).congr_fun ?_ measurableSet_Ioi
  exact fun t ht => (phaseTerm_eq h hu y ht).1.symm

theorem phaseDensity_int (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (y : ℝ) :
    IntegrableOn (phaseDensity L u y) (Ioi 0) :=
  (h.Jprime_mass.1.neg.mul_const y).integrableOn.add ((phaseTerm_int h hu y).const_mul _)

theorem logPart_axis (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (y : ℝ) :
    (logPart L u 0 y).im = -2 * ∫ t in Ioi (0:ℝ), phaseTerm L u y t := by
  have hi : (∫ r, (logTerm L u 0 y r).im) = (logPart L u 0 y).im :=
    integral_im (log_int h hu.1 0 y)
  have hi' : Integrable (fun t => (logTerm L u 0 y t).im) := (log_int h hu.1 0 y).im
  rw [← hi,half_integral hi',← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hh := phaseTerm_eq h hu y ht
  change _ + _ = -2 * phaseTerm L u y t
  rw [hh.1,hh.2]
  ring

theorem axial_formula (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (y : ℝ) :
    axial L u y = h₀ L + (y-π)/(2*π)*J L 0 +
      ((lin L u 0).im/2 + 2 * ∫ t in Ioi (0:ℝ), phaseTerm L u y t)/(2*π) := by
  rw [axial,H,add_re,ofReal_re,scale_re_one,sub_im,Complex.div_ofNat_im,center,logPart_axis h hu]
  field_simp
  ring

theorem axial_change (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u) (x y : ℝ) :
    2*π*(axial L u y-axial L u x) =
      ∫ t in Ioi (0:ℝ), phaseDensity L u y t - phaseDensity L u x t := by
  have hq (v : ℝ) : (∫ t in Ioi (0:ℝ), phaseDensity L u v t) =
      J L 0 * v + 2 * ∫ t in Ioi (0:ℝ), phaseTerm L u v t := by
    unfold phaseDensity
    have hnv : IntegrableOn (fun t => -Jprime L t * v) (Ioi 0) :=
      (h.Jprime_mass.1.neg.mul_const v).integrableOn
    rw [integral_add hnv ((phaseTerm_int h hu v).const_mul 2),integral_const_mul,integral_mul_const,integral_neg,
      Jprime_tail h,neg_neg]
  rw [integral_sub (phaseDensity_int h hu y) (phaseDensity_int h hu x),hq,hq,
    axial_formula h hu,axial_formula h hu]
  field_simp
  ring

end TetrationEnergy.Single.Weld
