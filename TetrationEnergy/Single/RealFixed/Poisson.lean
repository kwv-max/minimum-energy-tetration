import TetrationEnergy.Single.Energy

/-! Exponential series, including the signed column of the constant term. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {x y : ℝ}

structure Param (L : ℝ) where
  t : ℝ
  pos : 0 < t
  small : t ≤ 1
  fixed : L * exp t = t

theorem param_of_le {L : ℝ} (h₀ : 0 < L) (h₁ : L ≤ 1 / exp 1) :
    Nonempty (Param L) := by
  have hc : Continuous (fun x : ℝ => x / exp x) :=
    continuous_id.div continuous_exp (fun x => (exp_pos x).ne')
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show L ∈ Set.Icc ((0:ℝ) / exp 0) (1 / exp 1) from ⟨by simpa using h₀.le,h₁⟩)
  have heq : L * exp t = t := (div_eq_iff (exp_pos _).ne').mp he |>.symm
  exact ⟨t,(mul_pos h₀ (exp_pos t)).trans_eq heq,ht.2,heq⟩

def mass (x : ℝ) (i : ℕ) := exp (-x) * (x^i / (i.factorial:ℝ))

theorem exp_series (x : ℝ) : HasSum (fun i : ℕ => x^i / (i.factorial:ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem mass_sum (x : ℝ) : HasSum (mass x) 1 := by
  have h := (exp_series x).mul_left (exp (-x))
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  exact h

theorem mass_nonneg (hx : 0 ≤ x) (i : ℕ) : 0 ≤ mass x i := by
  unfold mass
  positivity

private theorem mass_succ (x : ℝ) (i : ℕ) :
    ((i:ℝ)+1)*mass x (i+1) = x*mass x i := by
  have hi : (0:ℝ) < i.factorial := by positivity
  unfold mass
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

private theorem move (f : ℕ → ℝ)
    (h : HasSum (fun i : ℕ => f (i+1)*mass x i) y) :
    HasSum (fun i : ℕ => ((i:ℝ)*f i)*mass x i) (x*y) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one,sum_singleton,Nat.cast_zero,zero_mul,sub_zero]
  refine (h.mul_left x).congr_fun fun i => ?_
  rw [Nat.cast_add,Nat.cast_one,mul_right_comm, mass_succ]
  ring

theorem moment1 (x : ℝ) : HasSum (fun i : ℕ => (i:ℝ) * mass x i) x := by
  simpa using move (x:=x) (y:=1) (fun _ => 1) (by simpa using mass_sum x)

theorem moment2 (x : ℝ) :
    HasSum (fun i : ℕ => (i:ℝ)^2 * mass x i) (x^2+x) := by
  have h : HasSum (fun i : ℕ => ((i+1:ℕ):ℝ) * mass x i) (x+1) := by
    refine ((moment1 x).add (mass_sum x)).congr_fun fun i => ?_
    push_cast
    ring
  simpa only [← sq,mul_add,mul_one] using move (fun i => (i:ℝ)) h

theorem moment3 (x : ℝ) :
    HasSum (fun i : ℕ => (i:ℝ)^3 * mass x i) (x^3+3*x^2+x) := by
  have h : HasSum (fun i : ℕ => ((i+1:ℕ):ℝ)^2 * mass x i) (x^2+x+2*x+1) := by
    refine (((moment2 x).add ((moment1 x).mul_left 2)).add (mass_sum x)).congr_fun fun i => ?_
    push_cast
    ring
  rw [show x^3+3*x^2+x = x*(x^2+x+2*x+1) by ring]
  refine (move (fun i => (i:ℝ)^2) h).congr_fun fun i => ?_
  ring

theorem moment4 (x : ℝ) :
    HasSum (fun i : ℕ => (i:ℝ)^4 * mass x i) (x^4+6*x^3+7*x^2+x) := by
  have h : HasSum (fun i : ℕ => ((i+1:ℕ):ℝ)^3 * mass x i)
      (x^3+3*x^2+x+3*(x^2+x)+3*x+1) := by
    refine ((((moment3 x).add ((moment2 x).mul_left 3)).add
      ((moment1 x).mul_left 3)).add (mass_sum x)).congr_fun fun i => ?_
    push_cast
    ring
  rw [show x^4+6*x^3+7*x^2+x = x*(x^3+3*x^2+x+3*(x^2+x)+3*x+1) by ring]
  refine (move (fun i => (i:ℝ)^3) h).congr_fun fun i => ?_
  ring

def slope (t : ℝ) := (1-t)/t
def weight (t : ℝ) (i : ℕ) := 1 + slope t * (i:ℝ)

variable {L : ℝ} (b : Param L)

include b in
theorem Param.Lpos : 0 < L :=
  pos_of_mul_pos_left (b.fixed.trans_gt b.pos) (exp_pos _).le

theorem Param.slope_nn : 0 ≤ slope b.t :=
  div_nonneg (sub_nonneg.mpr b.small) b.pos.le

theorem Param.weight_one (i : ℕ) : 1 ≤ weight b.t i :=
  le_add_of_nonneg_right (mul_nonneg b.slope_nn (by positivity))

theorem Param.weight_pos (i : ℕ) : 0 < weight b.t i :=
  one_pos.trans_le (b.weight_one i)

theorem Param.weight_mono : Monotone (weight b.t) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) b.slope_nn)

def source (t : ℝ) (i : ℕ) := weight t i * mass (-t) i / t

theorem Param.source_sum : HasSum (source b.t) 1 := by
  have ht := b.pos
  have h := ((mass_sum (-b.t)).add ((moment1 (-b.t)).mul_left (slope b.t))).div_const b.t
  rw [show (1 + slope b.t * -b.t)/b.t = 1 by unfold slope; field_simp; ring] at h
  refine h.congr_fun fun i => ?_
  unfold source weight
  ring

theorem source_budget (t : ℝ) : Summable (fun i : ℕ => (i:ℝ)^3 * |source t i|) := by
  have h := ((moment3 (-t)).add ((moment4 (-t)).mul_left (slope t))).div_const t
  have hs : Summable (fun i : ℕ => (i:ℝ)^3 * source t i) := by
    refine (h.congr_fun ?_).summable
    intro i
    unfold source weight
    ring
  simpa using hs.norm

def budget (t : ℝ) := ∑' i : ℕ, (i:ℝ)^3 * |source t i|

theorem budget_nn (t : ℝ) : 0 ≤ budget t :=
  tsum_nonneg fun i => by positivity

end TetrationEnergy.Single.RealFixed
