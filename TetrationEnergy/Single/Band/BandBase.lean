import TetrationEnergy.Single.Band.BandPrimitive
import TetrationEnergy.Single.Fixed.FixedGlue

/-! The basic coordinate has an actual complex derivative on both edges.
Coordinates on equivalent boundary points differ by the seam map. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Warp Fixed
open Fixed.Gluing (period down up)
open scoped Real ComplexConjugate

variable {L c : ℝ} {u : Cb} {z : ℂ}

abbrev base (u : Cb) (c : ℝ) := closedBand (tau u c) (upper (tau u c))

def gap (u : Cb) (c : ℝ) (z : ℂ) := z.im - tau u c z.re

theorem gap_cont (p : Outside L u c) : Continuous (gap u c) :=
  continuous_im.sub (p.vert.bottom.comp continuous_re)

theorem period_im : period.im = 2*π := by simp [Fixed.Gluing.period]

theorem gap_add (u : Cb) (c : ℝ) (z : ℂ) :
    gap u c (z+period) = gap u c z + 2*π := by
  rw [gap,gap,add_re,Fixed.Gluing.period_re,add_zero,add_im,period_im]
  ring

theorem gap_sub (u : Cb) (c : ℝ) (z : ℂ) :
    gap u c (z-period) = gap u c z - 2*π := by
  rw [gap,gap,sub_re,Fixed.Gluing.period_re,sub_zero,sub_im,period_im]
  ring

theorem mem_base : z ∈ base u c ↔ gap u c z ∈ Icc 0 (2*π) := by
  simp only [base,closedBand,mem_setOf_eq,mem_Icc,gap,upper]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem base_deriv (h : Certificate L) (p : Outside L u c) (hz : z ∈ base u c) :
    HasDerivAt (Φ L u c) (translate c (vector L (h₀ L) 1 u) z) z := by
  have ht : z - (c : ℂ)*I ∈ closedBand (bottom (path u)) (upper (bottom (path u))) := by
    rw [translate_mem_closed,move_upper]; exact hz
  have hd : 1*depth u (z - (c : ℂ)*I) ∈ Icc 0 (2*π) := by
    simp only [closedBand,mem_setOf_eq,mem_Icc,depth,foot,upper,bottom,one_mul] at ht ⊢
    constructor <;> linarith only [ht.1,ht.2]
  have hp := primitive_closed_deriv p.solved.1 abs_one
    (vector_cont h p.solved.1 (h₀ L) 1)
    (fun _ hw => (vector_diff h p.solved.1 abs_one hw).differentiableWithinAt)
    p.solved.vector_start (point 0 (2*π)) hd
  exact (hp.comp z ((hasDerivAt_id' z).sub_const ((c : ℂ)*I))).congr_deriv (mul_one _)

theorem base_reflect (h : Certificate L) (p : Outside L u c) (z : ℂ) :
    Φ L u c (-conj z) = -conj (Φ L u c z) := by
  rw [Φ,translate,translate,show -conj z - (c : ℂ)*I = -conj (z - (c : ℂ)*I) by
    rw [map_sub,map_mul,conj_ofReal,conj_I];ring]
  exact p.solved.sigma_reflect h abs_one (outer_bounds h)
    (show (point 0 (2*π)).re = 0 by simp) _

theorem gap_reflect (h : Certificate L) (p : Outside L u c) (z : ℂ) :
    gap u c (-conj z) = gap u c z := by
  have he := (path_seam p.solved.1).bottom_even
    (p.solved.path_reflect h abs_one (outer_bounds h)) z.re
  rw [gap,gap,neg_re,conj_re,neg_im,conj_im,neg_neg]
  simp only [tau,move,he]

def head (u : Cb) (c t : ℝ) := path u t + (c : ℂ)*I

theorem head_deriv (u : Cb) (c t : ℝ) :
    HasDerivAt (head u c) (exp (u t)) t := (path_deriv u t).add_const _

theorem head_gap (p : Outside L u c) (t : ℝ) : gap u c (head u c t) = 2*π := by
  simp only [gap,head,tau,move,bottom,add_re,add_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,
    neg_zero,add_zero,(path_seam p.solved.1).parameter_left]
  ring

theorem edge_rep (p : Outside L u c) (hz : gap u c z = 2*π) :
    head u c (parameter (path u) z.re) = z := by
  unfold gap tau move bottom at hz
  apply Complex.ext
  · simp [head,(path_seam p.solved.1).parameter_spec]
  · rw [head,add_im,mul_I_im,ofReal_re]
    linarith only [hz]

theorem head_value (p : Outside L u c) (t : ℝ) :
    Φ L u c (head u c t) = point t (2*π) := by
  rw [Φ,translate,head,add_sub_cancel_right,outer_head p.solved]

theorem tail_value (h : Certificate L) (p : Outside L u c) (t : ℝ) :
    Φ L u c (head u c t-period) = point (g L t) (θ L) := by
  rw [Φ,translate,head,add_sub_right_comm,add_sub_cancel_right]
  exact outer_tail h p.solved _

theorem down_value (h : Certificate L) (p : Outside L u c) (t : ℝ) :
    down L (Φ L u c (head u c t)) = Φ L u c (head u c t-period) := by
  rw [head_value p,tail_value h p,Gluing.down,point,point,ofReal_mul,ofReal_ofNat,
    show 2*(π:ℂ)*I = period by rfl,add_sub_cancel_right,h.G_real]

theorem up_value (h : Certificate L) (p : Outside L u c) (t : ℝ) :
    up L (Φ L u c (head u c t-period)) = Φ L u c (head u c t) := by
  rw [← down_value h p,h.up_down]
  rw [head_value p,sub_im,point_im,period_im,sub_self,abs_zero]
  norm_num

end TetrationEnergy.Single.Band
