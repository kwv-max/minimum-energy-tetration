import TetrationEnergy.Single.Montel.MontelCorners
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Coordinates on the two open arcs. With clockwise angle t, the real
strip coordinate increases on the right arc and decreases on the left one. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Arc
open MeasureTheory Real Set
variable {T t : ℝ}

def abscissa (T t : ℝ) : ℝ := log (sin ((T+t)/2)) - log (sin ((T-t)/2))

def speed (T t : ℝ) : ℝ := sin T / (2 * sin ((T+t)/2) * sin ((T-t)/2))

theorem speed_abs (T t : ℝ) :
    |speed T t| = 2 * |sin T| / ‖diskFactor T (circleMap 0 1 (-t))‖ := by
  rw [norm_diskFactor_circleMap,Real.norm_eq_abs,show cos t - cos T =
    2 * sin ((T+t)/2) * sin ((T-t)/2) by rw [← neg_sub,cos_sub_cos]; ring,
    abs_mul,abs_of_pos (show (0 : ℝ) < 2 by norm_num),speed,abs_div]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm

theorem signs_right (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo (-T) T) :
    0 < sin ((T+t)/2) ∧ 0 < sin ((T-t)/2) := by
  constructor <;> apply sin_pos_of_pos_of_lt_pi <;> linarith [hT.1,hT.2,ht.1,ht.2]

theorem signs_left (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo T (2*π-T)) :
    0 < sin ((T+t)/2) ∧ sin ((T-t)/2) < 0 := by
  constructor
  · apply sin_pos_of_pos_of_lt_pi <;> linarith [hT.1,ht.1,ht.2]
  · rw [← neg_pos,← sin_neg]
    apply sin_pos_of_pos_of_lt_pi <;> linarith [hT.1,ht.1,ht.2]

theorem hasDerivAt (h₁ : 0 < sin ((T+t)/2)) (h₂ : sin ((T-t)/2) ≠ 0) :
    HasDerivAt (abscissa T) (speed T t) t := by
  have hp := ((((hasDerivAt_id' t).const_add T).div_const 2).sin).log h₁.ne'
  have hm := ((((hasDerivAt_id' t).const_sub T).div_const 2).sin).log h₂
  have h : sin T = sin ((T+t)/2) * cos ((T-t)/2) + cos ((T+t)/2) * sin ((T-t)/2) := by
    rw [← sin_add, show (T+t)/2 + (T-t)/2 = T by ring]
  apply (hp.sub hm).congr_deriv
  unfold speed
  rw [h]
  field_simp
  ring

theorem exp_right (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo (-T) T) :
    exp (abscissa T t) = sin ((T+t)/2) / sin ((T-t)/2) := by
  obtain ⟨hp,hm⟩ := signs_right hT ht
  rw [abscissa,exp_sub,exp_log hp,exp_log hm]

theorem exp_left (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo T (2*π-T)) :
    exp (abscissa T t) = -(sin ((T+t)/2) / sin ((T-t)/2)) := by
  obtain ⟨hp,hm⟩ := signs_left hT ht
  rw [abscissa,exp_sub,exp_log hp,exp_log_eq_abs hm.ne,abs_of_neg hm,div_neg]

theorem deriv_right (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo (-T) T) :
    HasDerivAt (abscissa T) (speed T t) t :=
  hasDerivAt (signs_right hT ht).1 (signs_right hT ht).2.ne'

theorem deriv_left (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo T (2*π-T)) :
    HasDerivAt (abscissa T) (speed T t) t :=
  hasDerivAt (signs_left hT ht).1 (signs_left hT ht).2.ne

theorem mono_right (hT : T ∈ Ioo 0 π) : StrictMonoOn (abscissa T) (Ioo (-T) T) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht =>
    (deriv_right hT ht).continuousAt.continuousWithinAt)
  intro t ht
  obtain ⟨hp,hm⟩ := signs_right hT (interior_subset ht)
  have h := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  rw [(deriv_right hT (interior_subset ht)).deriv,speed]
  positivity

theorem anti_left (hT : T ∈ Ioo 0 π) : StrictAntiOn (abscissa T) (Ioo T (2*π-T)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun _ ht =>
    (deriv_left hT ht).continuousAt.continuousWithinAt)
  intro t ht
  obtain ⟨hp,hm⟩ := signs_left hT (interior_subset ht)
  rw [(deriv_left hT (interior_subset ht)).deriv,speed]
  exact div_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi hT.1 hT.2)
    (mul_neg_of_pos_of_neg (by positivity) hm)

/-- Solve the sine ratio by the intermediate value theorem, including all
real abscissas without assigning limiting values at the two corners. -/
theorem image_right (hT : T ∈ Ioo 0 π) : abscissa T '' Ioo (-T) T = univ := by
  apply eq_univ_of_forall
  intro x
  let f := fun t => sin ((T+t)/2) - exp x * sin ((T-t)/2)
  have hlo : f (-T) < 0 := by
    simp only [f,add_neg_cancel,zero_div,sin_zero,sub_neg_eq_add,
      show (T+T)/2 = T by ring,zero_sub,neg_lt_zero]
    exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi hT.1 hT.2)
  have hhi : 0 < f T := by
    simpa [f,show (T+T)/2 = T by ring] using sin_pos_of_pos_of_lt_pi hT.1 hT.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (show -T ≤ T by linarith [hT.1])
    (show ContinuousOn f _ by unfold f; fun_prop) ⟨hlo,hhi⟩
  refine ⟨t,ht,exp_injective ?_⟩
  rw [exp_right hT ht, div_eq_iff (signs_right hT ht).2.ne']
  exact sub_eq_zero.mp he

theorem image_left (hT : T ∈ Ioo 0 π) : abscissa T '' Ioo T (2*π-T) = univ := by
  apply eq_univ_of_forall
  intro x
  let f := fun t => sin ((T+t)/2) + exp x * sin ((T-t)/2)
  have hlo : f (2*π-T) < 0 := by
    simp only [f,show (T+(2*π-T))/2 = π by ring,sin_pi,zero_add,
      show (T-(2*π-T))/2 = T-π by ring, sin_sub_pi]
    exact mul_neg_of_pos_of_neg (exp_pos _) (neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi hT.1 hT.2))
  have hhi : 0 < f T := by
    simpa [f,show (T+T)/2 = T by ring] using sin_pos_of_pos_of_lt_pi hT.1 hT.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (show T ≤ 2*π-T by linarith [hT.2])
    (show ContinuousOn f _ by unfold f; fun_prop) ⟨hlo,hhi⟩
  refine ⟨t,ht,exp_injective ?_⟩
  rw [exp_left hT ht,neg_eq_iff_eq_neg,div_eq_iff (signs_left hT ht).2.ne,neg_mul]
  exact eq_neg_of_add_eq_zero_left he

end TetrationEnergy.Single.Arc
