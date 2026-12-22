import TetrationEnergy.Single.Fixed.FixedGeometry

/-! The rational coefficients in §3, in consecutive even/odd pairs.
Horner evaluation in z² gives bounds on both the polynomial and its
derivative throughout the closed unit disk. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex (I)
open scoped ComplexConjugate

abbrev Pairs := List (ℤ × ℤ)

def dataTwo : Pairs :=
  [(-71615998,-573880956), (51329560,-142974895), (5757024,-59502842),
    (1054460,-30459461), (64334,-17870570), (-164917,-11507483),
    (-208612,-7919664), (-201294,-5750990), (-182253,-4353216),
    (-162167,-3433188), (-145958,-2804319), (-134185,-2400699),
    (-130069,-2173810), (-140120,-2223285), (-202811,-3314496)]

def dataE : Pairs :=
  [(-187933921,-801035921), (120688453,-206458259), (16335949,-92870906),
    (4296369,-49157422), (1081203,-29531673), (130506,-19357990),
    (-181630,-13516764), (-278532,-9937573), (-300309,-7605706),
    (-293764,-6058964), (-281808,-4997171), (-271233,-4317948),
    (-273102,-3948530), (-304686,-4089297), (-438406,-6071039)]

namespace Pairs

def realSum : Pairs → ℤ
  | [] => 0
  | (u,_) :: l => u + realSum l

def imagSum : Pairs → ℤ
  | [] => 0
  | (_,v) :: l => v + imagSum l

def mass : Pairs → ℤ
  | [] => 0
  | (u,v) :: l => |u| + |v| + mass l

def weight : Pairs → ℤ
  | [] => 0
  | (u,v) :: l => 2 * (|u| + |v| + mass l) + |v| + weight l

def poly : Pairs → ℂ → ℂ
  | [],_ => 0
  | (u,v) :: l, z => z^2 * (((u : ℂ) + (v : ℂ)*I*z) + poly l z)

def dpoly : Pairs → ℂ → ℂ
  | [],_ => 0
  | (u,v) :: l, z =>
      2*z*(((u : ℂ) + (v : ℂ)*I*z) + poly l z) + z^2 * ((v : ℂ)*I + dpoly l z)

theorem at_one (l : Pairs) : poly l 1 = (realSum l : ℂ) + (imagSum l : ℂ)*I := by
  induction l with
  | nil => simp [poly,realSum,imagSum]
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    simp only [poly,realSum,imagSum,ih,Int.cast_add]
    ring

theorem reflect (l : Pairs) (z : ℂ) : poly l (-conj z) = conj (poly l z) := by
  induction l with
  | nil => simp [poly]
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    simp [poly,ih]

theorem derivative (l : Pairs) (z : ℂ) : HasDerivAt (poly l) (dpoly l z) z := by
  induction l with
  | nil => simpa [poly,dpoly] using hasDerivAt_const z (0:ℂ)
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    have hd := ((hasDerivAt_id' z).pow 2).fun_mul
      ((((hasDerivAt_id' z).const_mul ((v:ℂ)*I)).const_add (u:ℂ)).fun_add ih)
    simpa [poly,dpoly] using hd

private theorem linear {z : ℂ} (u v : ℤ) (hz : ‖z‖ ≤ 1) :
    ‖(u : ℂ) + (v : ℂ)*I*z‖ ≤ |(u:ℝ)| + |(v:ℝ)| := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_intCast,Complex.norm_I,mul_one]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hz)

theorem bounded (l : Pairs) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖poly l z‖ ≤ (mass l : ℝ) ∧ ‖dpoly l z‖ ≤ (weight l : ℝ) := by
  induction l with
  | nil => simp [poly,dpoly,mass,weight]
  | cons w l ih =>
    rcases w with ⟨u,v⟩
    have hz' : ‖z^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have h := (norm_add_le _ _).trans (add_le_add (linear u v hz) ih.1)
    have hk : ‖(v:ℂ)*I + dpoly l z‖ ≤ |(v:ℝ)| + (weight l : ℝ) := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_intCast,Complex.norm_I,mul_one]
      exact add_le_add le_rfl ih.2
    have ht : ‖(2:ℂ)*z‖ ≤ 2 := by
      rw [norm_mul,Complex.norm_two]
      exact mul_le_of_le_one_right (by norm_num) hz
    simp only [poly,dpoly,mass,weight,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_ofNat]
    constructor
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz').trans h
    · apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul (z^2)]
      refine (add_le_add (mul_le_mul ht h (norm_nonneg _) (by norm_num))
        ((mul_le_of_le_one_left (norm_nonneg _) hz').trans hk)).trans_eq ?_
      ring

theorem imag_bound (l : Pairs) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(poly l z).im| ≤ (weight l : ℝ)*|z.re| := by
  have hs := convex_closedBall (0:ℂ) 1
  have hd (w : ℂ) (hw : w ∈ Metric.closedBall (0:ℂ) 1) :
      ‖deriv (poly l) w‖ ≤ (weight l : ℝ) := by
    rw [(derivative l w).deriv]
    exact (bounded l (mem_closedBall_zero_iff.mp hw)).2
  have hb := hs.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (derivative l w).differentiableAt) hd
    (show -conj z ∈ Metric.closedBall (0:ℂ) 1 by simpa [Metric.mem_closedBall] using hz)
    (mem_closedBall_zero_iff.mpr hz)
  rw [reflect,Complex.sub_conj,sub_neg_eq_add,Complex.add_conj,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  linarith only [hb]

end Pairs

theorem dataTwo_totals :
    dataTwo.length = 15 ∧ Pairs.realSum dataTwo = -15083006 ∧
    Pairs.imagSum dataTwo = -870569874 ∧ Pairs.mass dataTwo = 1002063636 ∧
    Pairs.weight dataTwo = 4621786670 := by decide

theorem dataE_totals :
    dataE.length = 15 ∧ Pairs.realSum dataE = -48024911 ∧
    Pairs.imagSum dataE = -1258955163 ∧ Pairs.mass dataE = 1592045034 ∧
    Pairs.weight dataE = 7447297079 := by decide

end TetrationEnergy.Single.Fixed
