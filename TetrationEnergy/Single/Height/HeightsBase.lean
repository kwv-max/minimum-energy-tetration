import TetrationEnergy.Single.Height.Recover

/-! Extend a real inverse from heights [−1,0] to (−2,∞). The formulas
for neighboring closed cells coincide at the integer endpoints. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

/-- One backwards logarithm to the left of −1 and a finite number of
forward exponentials to the right of 0. Only heights above −2 are used. -/
def heightExtension (L : ℝ) (t : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -1 then Real.log (t (x+1)) / L
  else (fun y : ℝ => Real.exp (L*y))^[⌈x⌉₊] (t (x - (⌈x⌉₊:ℝ)))

variable {t : ℝ → ℝ} {x L : ℝ}

theorem heightExtension_base (L : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) :
    heightExtension L t x = t x := by
  simp [heightExtension,not_lt.mpr hx.1,Nat.ceil_eq_zero.mpr hx.2]

theorem heightExtension_backward (L : ℝ) (hm : t (-1) = 0) (hz : t 0 = 1)
    (hx : x ∈ Ioc (-2:ℝ) (-1)) :
    heightExtension L t x = Real.log (t (x+1)) / L := by
  rcases hx.2.eq_or_lt with rfl | h
  · rw [heightExtension_base L (by norm_num : (-1:ℝ) ∈ Icc (-1) 0),hm,neg_add_cancel,hz,
      Real.log_one,zero_div]
  · exact if_pos h

theorem heightExtension_forward (L : ℝ) (hm : t (-1) = 0) (hz : t 0 = 1)
    (n : ℕ) (hx : x ∈ Icc ((n:ℝ)-1) n) :
    heightExtension L t x = (fun y : ℝ => Real.exp (L*y))^[n] (t (x-n)) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero,zero_sub] at hx
    simpa using heightExtension_base (t := t) L hx
  | succ n =>
    rw [Nat.cast_succ,add_sub_cancel_right] at hx
    have h : ¬ x < -1 := not_lt.mpr ((by linarith [Nat.cast_nonneg (α := ℝ) n] :
      (-1:ℝ) ≤ n).trans hx.1)
    rw [heightExtension,if_neg h]
    rcases hx.1.eq_or_lt with h' | h'
    · rw [← h',Nat.ceil_natCast,sub_self,hz,Nat.cast_succ,
        show (n:ℝ) - (n+1) = -1 by ring,hm,Function.iterate_succ_apply]
      simp
    · have he : ⌈x⌉₊ = n+1 := le_antisymm (Nat.ceil_le.mpr (by simpa using hx.2))
        (Nat.add_one_le_ceil_iff.mpr h')
      rw [he]

theorem height_cell (hx : -1 ≤ x) : x ∈ Icc ((⌈x⌉₊:ℝ)-1) ⌈x⌉₊ := by
  refine ⟨?_,Nat.le_ceil x⟩
  rcases le_total x 0 with h | h
  · simpa only [Nat.ceil_eq_zero.mpr h,Nat.cast_zero,zero_sub] using hx
  · linarith only [Nat.ceil_lt_add_one h]

theorem heightExtension_step (hL : 0 < L) (hm : t (-1) = 0) (hz : t 0 = 1)
    (hp : ∀ h ∈ Ioc (-1:ℝ) 0, 0 < t h) (hx : -2 < x) :
    heightExtension L t (x+1) = Real.exp (L * heightExtension L t x) := by
  rcases lt_or_ge x (-1) with h | h
  · have h' : x+1 ∈ Ioc (-1:ℝ) 0 := ⟨by linarith,by linarith⟩
    rw [heightExtension_base L (Ioc_subset_Icc_self h'),heightExtension_backward L hm hz ⟨hx,h.le⟩,
      mul_div_cancel₀ _ hL.ne',Real.exp_log (hp _ h')]
  · have h' := height_cell h
    have hy : x+1 ∈ Icc (((⌈x⌉₊+1:ℕ):ℝ)-1) ((⌈x⌉₊+1:ℕ):ℝ) := by
      rw [Nat.cast_succ]
      exact ⟨by linarith only [h'.1],by linarith only [h'.2]⟩
    rw [heightExtension_forward L hm hz _ hy,heightExtension_forward L hm hz _ h',
      Nat.cast_succ,add_sub_add_right_eq_sub,Function.iterate_succ_apply']

theorem heightExtension_ends (L : ℝ) (hm : t (-1) = 0) (hz : t 0 = 1) :
    heightExtension L t (-1) = 0 ∧ heightExtension L t 0 = 1 ∧
      heightExtension L t 1 = Real.exp L := by
  refine ⟨(heightExtension_base L (by norm_num : (-1:ℝ) ∈ Icc (-1) 0)).trans hm,
    (heightExtension_base L (by norm_num : (0:ℝ) ∈ Icc (-1) 0)).trans hz,?_⟩
  rw [heightExtension_forward L hm hz 1 (by norm_num : (1:ℝ) ∈ Icc ((1:ℕ)-1:ℝ) (1:ℕ))]
  simp [hz]

end TetrationEnergy.Single

