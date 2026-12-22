import TetrationEnergy.Single.RealFixed.Shape.Piece

/-! Integer samples, order preservation and their shared upper bound. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L) {T U : ℝ → ℝ}

theorem integer_same (hT : HeightSolution L T) (hU : HeightSolution L U) (n : ℕ) :
    T n = U n := by
  induction n with
  | zero => simp [hT.zero,hU.zero]
  | succ n ih =>
    have hn : (-2:ℝ) < n := by have := Nat.cast_nonneg (α:=ℝ) n; linarith
    rw [Nat.cast_add_one,hT.step _ hn,hU.step _ hn,ih]

theorem translate_same (hT : HeightSolution L T) (hU : HeightSolution L U)
    (hx : -2 < x) (hy : -2 < y) (he : T x = U y) (n : ℕ) :
    T (n+x) = U (n+y) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    have hn := Nat.cast_nonneg (α:=ℝ) n
    rw [Nat.cast_add_one,add_right_comm,add_right_comm (n:ℝ) 1 y,
      hT.step _ (by linarith : -2 < n+x),hU.step _ (by linarith : -2 < n+y),ih]

theorem cell_pos (hT : HeightSolution L T) (n : ℕ) :
    0 < T (n+1) - T n := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  exact sub_pos.mpr (hT.strict (show -2 < (n:ℝ) by linarith)
    (show -2 < (n:ℝ)+1 by linarith) (by linarith))

theorem Param.below (hT : HeightSolution L T) (hx : -2 < x) : T x < exp p.t := by
  have he := integer_same hT p.real_tower.1 ⌈x⌉₊
  have hn := Nat.le_ceil x
  exact (hT.strict.monotoneOn hx (lt_of_lt_of_le hx hn) hn).trans_lt
    (he.trans_lt (p.height_range p.unit_speed (by
      have := Nat.cast_nonneg (α:=ℝ) ⌈x⌉₊; linarith)).2)

theorem Param.integer_limit (hT : HeightSolution L T) :
    Tendsto (fun n : ℕ => T (n+1)) atTop (𝓝 (exp p.t)) := by
  refine (p.real_tower.2.2.comp
    (tendsto_atTop_add_const_right (l:=atTop) 1
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).congr' ?_
  filter_upwards with n
  simpa [Function.comp_def] using integer_same p.real_tower.1 hT (n+1)

theorem next_chord (hT : HeightSolution L T) (hx : -2 < x) (hy : -2 < y) :
    (L*T (x+1)) * (T y - T x) ≤ T (y+1) - T (x+1) := by
  have hu : T (y+1) = T (x+1) * exp (L*(T y - T x)) := by
    rw [hT.step _ hy,hT.step _ hx,← exp_add,
      show L*T x+L*(T y-T x) = L*T y by ring]
  have hp : 0 < T (x+1) := by rw [hT.step _ hx]; exact exp_pos _
  rw [hu]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (L*(T y-T x))) hp.le]

end TetrationEnergy.Single.RealFixed
