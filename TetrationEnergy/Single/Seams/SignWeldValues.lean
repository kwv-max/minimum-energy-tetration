import TetrationEnergy.Single.Seams.SignWeldInterior
import TetrationEnergy.Single.Welding.WeldBootstrap

/-!
# Certified interior bounds for both bases

The estimates hold for every translated exterior strip obtained
from the integral equation.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Fixed Contour Warp
open Complex (I)
variable {L c A B C a b K M M₂ M₃ y : ℝ} {u : Cb}

theorem Outside.strip_two (p : Outside (log 2) u c) :
    StripBounds (log 2) u c 0.1341 0.2464 0.05925 0.0594 1.14 1.28 1.253 0.029 0.025 := by
  have ht := tight_two p.solved
  refine p.strip_bounds Fixed.two ht.lower ht.upper ht.angle (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (p.pole_two (ht.slant.mono (by norm_num) p.solved.1))
  · rw [← div_le_iff₀ (by norm_num)]
    apply exp_lower <;> norm_num [ePoly]
  · apply exp_upper <;> norm_num [ePoly]

theorem Outside.strip_e (p : Outside 1 u c) :
    StripBounds 1 u c 0.1486 0.3322 0.09694 0.0974 1.15 1.40 1.353 0.056 0.057 := by
  have ht := tight_e p.solved
  refine p.strip_bounds Fixed.e ht.lower ht.upper ht.angle (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (p.pole_e (ht.slant.mono (by norm_num) p.solved.1))
  · rw [← div_le_iff₀ (by norm_num)]
    apply exp_lower <;> norm_num [ePoly]
  · apply exp_upper <;> norm_num [ePoly]

theorem StripBounds.field (s : StripBounds L u c A B C K a b M M₂ M₃)
    (p : Outside L u c) (x : ℝ) (hy : y ∈ Icc 0 (2*π)) :
    (H L (h₀ L) 1 u x y).re ∈ Icc A B := by
  let z := atFiber u x y + (c:ℂ)*I
  have hz : z ∈ closedBand (tau u c) (upper (tau u c)) := by
    rw [tau,← move_upper,← translate_mem_closed]
    simp only [z,add_sub_cancel_right,closedBand,mem_setOf_eq,mem_Icc,bottom,upper,
      atFiber,Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,
      Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,(path_seam p.solved.1).parameter_left]
    constructor <;> linarith only [hy.1,hy.2]
  have ht := s.real _ (p.vert.maps_closed p.edges hz)
  have he : χ L u c (Φ L u c z) = z := p.vert.chi_closed_left p.edges hz
  rw [stripH,he,translate,show z - (c:ℂ)*I = atFiber u x y from add_sub_cancel_right _ _,
    planeH_at p.solved.1] at ht
  exact ht

theorem StripBounds.axis_im (s : StripBounds L u c A B C K a b M M₂ M₃)
    (h : Certificate L) (hK : 0 ≤ K) (t : ℝ) :
    |(deriv (χ L u c) (axis t)).im| ≤ K*M :=
  (s.slant _ (axis_flat h t)).trans
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (s.pole t).1) hK)

end TetrationEnergy.Single.Weld
