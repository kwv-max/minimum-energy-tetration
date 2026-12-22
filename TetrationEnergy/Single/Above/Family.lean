import TetrationEnergy.Single.RealFixed.Shape.LogSpeed

/-! A continuous family of seeds. Only the intermediate value theorem is needed for the normalizing coefficient. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {L u d x : ℝ}

/-- A perturbation that preserves the first derivative and matches the two second derivatives. -/
def shape (u x : ℝ) := x^2 + u*x^2*(1-x)^2
def slope (u x : ℝ) := 2*x + 2*u*x*(1-x)*(1-2*x)
def bend (u x : ℝ) := 2 + u*(12*(x-1/2)^2-1)

theorem shape_deriv (u x : ℝ) : HasDerivAt (shape u) (slope u x) x := by
  have h := hasDerivAt_id' x
  have hh := (h.pow 2).add (((h.pow 2).const_mul u).mul ((h.const_sub 1).pow 2))
  unfold shape slope
  convert hh using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)

theorem slope_deriv (u x : ℝ) : HasDerivAt (slope u) (bend u x) x := by
  have h := hasDerivAt_id' x
  have hh := (h.const_mul 2).add
    (((h.const_mul (2*u)).mul (h.const_sub 1)).mul ((h.const_mul 2).const_sub 1))
  unfold slope bend
  convert hh using 1 <;> first | rfl | (simp only [Pi.mul_apply]; ring)

theorem bend_pos (hu : u ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < bend u x := by
  unfold bend
  linarith only [hu.2,mul_nonneg hu.1 (sq_nonneg (x-1/2))]

def area (u d x : ℝ) := ∫ t in (0:ℝ)..x, exp (d*shape u t)
def balance (u d : ℝ) := 2*d*area u d 1 - exp d + d

theorem area_deriv (u d x : ℝ) : HasDerivAt (area u d) (exp (d*shape u x)) x := by
  have hc : Continuous (fun t => exp (d*shape u t)) := by unfold shape; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem balance_cont (u : ℝ) : Continuous (balance u) := by
  have h : Continuous (fun d => area u d 1) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun d t => exp (d*shape u t)) _ 0 1
    unfold Function.uncurry shape
    fun_prop
  unfold balance
  fun_prop

theorem balance_lower (hu : 0 ≤ u) (hd : 0 ≤ d) : d-1 ≤ balance u d := by
  let f := fun t : ℝ => exp (d*t^2)
  let g := fun t : ℝ => 2*d*t*exp (d*t^2)
  have hg (t : ℝ) : HasDerivAt f (g t) t := by
    unfold f g
    convert ((((hasDerivAt_id' t).pow 2).const_mul d).exp) using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)
  have hc : Continuous g := by unfold g; fun_prop
  have hs : Continuous (fun t : ℝ => 2*d*exp (d*shape u t)) := by unfold shape; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hg t) (hc.intervalIntegrable 0 1)
  have hm := intervalIntegral.integral_mono_on zero_le_one (μ:=MeasureTheory.volume)
    (hc.intervalIntegrable 0 1) (hs.intervalIntegrable 0 1) (fun t ht => by
      unfold g
      have hh : t^2 ≤ shape u t :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu (sq_nonneg _)) (sq_nonneg _))
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) ht.2)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hd)) (exp_pos _).le (by positivity))
  rw [he,intervalIntegral.integral_const_mul] at hm
  simp only [f,one_pow,mul_one,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,exp_zero] at hm
  unfold balance area
  linarith only [hm]

theorem balance_exists (hl : -1 < log L) (hu : 0 ≤ u) :
    ∃ d : ℝ, 0 < d ∧ balance u d = log L := by
  have hd : 0 < log L+1 := by linarith
  have hz : balance u 0 = -1 := by simp [balance]
  obtain ⟨d,hd',he⟩ := intermediate_value_Icc hd.le (balance_cont u).continuousOn
    (show log L ∈ Icc _ _ from ⟨hz.trans_le hl.le,by linarith only [balance_lower hu hd.le]⟩)
  exact ⟨d,hd'.1.lt_of_ne (by rintro rfl; linarith),he⟩

end TetrationEnergy.Single.Above
