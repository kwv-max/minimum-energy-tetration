import TetrationEnergy.Single.RealFixed.Controlled

/-! A mean value formula for all derivatives of the removable quotient at the left seed endpoint. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set Filter Topology
variable {t : ℝ → ℝ} {j : ℕ} {x : ℝ}

def quotient (t : ℝ → ℝ) (x : ℝ) := t x / (x+1)

def numerator (t : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => t
  | j+1 => fun x => (x+1)^(j+1) * iteratedDeriv (j+1) t x -
      (j+1:ℝ) * numerator t j x

theorem numerator_zero (ht : t (-1) = 0) (j : ℕ) : numerator t j (-1) = 0 := by
  induction j with
  | zero => exact ht
  | succ j ih => simp [numerator,ih]

theorem jet_regular {n : ℕ} (h : ContDiffAt ℝ (↑(j+n) : WithTop ℕ∞) t x) :
    ContDiffAt ℝ n (iteratedDeriv j t) x := by
  induction j generalizing t with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ']
    exact ih (h.derivWithin (by push_cast; rw [add_right_comm]))

theorem jet_diff (h : ContDiffAt ℝ (↑(j+1) : WithTop ℕ∞) t x) :
    HasDerivAt (iteratedDeriv j t) (iteratedDeriv (j+1) t x) x := by
  rw [iteratedDeriv_succ]
  exact ((jet_regular h).differentiableAt (by simp)).hasDerivAt

theorem numerator_diff (h : ContDiffAt ℝ (↑(j+1) : WithTop ℕ∞) t x) :
    HasDerivAt (numerator t j) ((x+1)^j * iteratedDeriv (j+1) t x) x := by
  induction j with
  | zero => simpa [numerator] using jet_diff h
  | succ j ih =>
    have hj : ContDiffAt ℝ (↑(j+1) : WithTop ℕ∞) t x :=
      h.of_le (by exact_mod_cast Nat.le_succ _)
    have hu : HasDerivAt (fun y : ℝ => y+1) 1 x := (hasDerivAt_id' x).add_const 1
    have hh := ((hu.pow (j+1)).mul (jet_diff h)).sub ((ih hj).const_mul (j+1:ℝ))
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hh
    rw [numerator]
    convert hh using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)

theorem numerator_eq (h : ContDiffAt ℝ j t x) (hx : -1 < x) :
    iteratedDeriv j (quotient t) x = numerator t j x / (x+1)^(j+1) := by
  induction j generalizing x with
  | zero => simp [quotient,numerator]
  | succ j ih =>
    have hx' : 0 < x+1 := by linarith
    have he : iteratedDeriv j (quotient t) =ᶠ[𝓝 x]
        fun y => numerator t j y / (y+1)^(j+1) := by
      filter_upwards [h.eventually (by simp),Ioi_mem_nhds hx] with y hy hy'
      exact ih (hy.of_le (by exact_mod_cast Nat.le_succ j)) hy'
    have hu : HasDerivAt (fun y : ℝ => y+1) 1 x := (hasDerivAt_id' x).add_const 1
    have hd := (numerator_diff h).div (hu.pow (j+1)) (by
      exact pow_ne_zero _ hx'.ne')
    rw [iteratedDeriv_succ,he.deriv_eq,numerator]
    refine hd.deriv.trans ?_
    simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring

/-- One Cauchy mean value step replaces the apparent singularity by a higher derivative. -/
theorem quotient_mean (ht : t (-1) = 0)
    (h : ∀ y ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (↑(j+1) : WithTop ℕ∞) t y)
    (hx : x ∈ Ioc (-1:ℝ) 0) :
    ∃ y ∈ Icc (-1:ℝ) 0, iteratedDeriv j (quotient t) x =
      iteratedDeriv (j+1) t y / (j+1:ℝ) := by
  have hm : Icc (-1:ℝ) x ⊆ Icc (-1:ℝ) 0 := Icc_subset_Icc_right hx.2
  have hc : ContinuousOn (numerator t j) (Icc (-1) x) :=
    fun y hy => (numerator_diff (h _ (hm hy))).continuousAt.continuousWithinAt
  have hg (y : ℝ) : HasDerivAt (fun z : ℝ => (z+1)^(j+1)) ((j+1:ℝ) * (y+1)^j) y := by
    have hy := ((hasDerivAt_id' y).add_const 1).pow (j+1)
    simp at hy
    exact hy
  obtain ⟨y,hy,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (numerator t j)
    (fun z => (z+1)^j * iteratedDeriv (j+1) t z) hx.1 hc
    (fun _ hy => numerator_diff (h _ (hm (Ioo_subset_Icc_self hy))))
    _ _ (fun y _ => (hg y).continuousAt.continuousWithinAt) (fun y _ => hg y)
  have hx' : 0 < x+1 := by linarith only [hx.1]
  have hy' : 0 < y+1 := by linarith only [hy.1]
  refine ⟨y,hm (Ioo_subset_Icc_self hy),?_⟩
  rw [numerator_eq ((h _ (Ioc_subset_Icc_self hx)).of_le (by exact_mod_cast Nat.le_succ j)) hx.1]
  rw [numerator_zero ht,neg_add_cancel,zero_pow (by omega : j+1 ≠ 0),sub_zero,sub_zero] at he
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  apply mul_left_cancel₀ (pow_ne_zero j hy'.ne')
  linear_combination -he

end TetrationEnergy.Single.RealFixed
