import TetrationEnergy.Single.RealFixed.Shape.Cells

/-! The one-step lower inequality forces the limiting fraction of each integer increment. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L) {T U : ℝ → ℝ}

def fractionAt (T : ℝ → ℝ) (x : ℝ) (n : ℕ) :=
  (T (n+x)-T n)/(T (n+1)-T n)

theorem complement_mem (hx : x ∈ Ioo (0:ℝ) 1) : 1-x ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩

theorem Param.upper_fraction (hT : HeightSolution L T) (hx : x ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hc : piece p.t (1-x) * (T (n+x+1) - T (n+x)) ≤ T (n+1) - T (n+x)) :
    fractionAt T x n ≤
      (1-piece p.t (1-x)) / (1-piece p.t (1-x) + (L*T (n+1))*piece p.t (1-x)) := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have h := next_chord hT (by linarith : -2 < (n:ℝ))
    (by linarith [hx.1] : -2 < n+x)
  obtain ⟨ha,hb⟩ := p.piece_mem (complement_mem hx)
  have hd : 0 < T (n+1) := by
    rw [hT.step _ (by linarith : -2 < (n:ℝ))]
    exact exp_pos _
  have hp := add_pos (sub_pos.mpr hb) (mul_pos (mul_pos p.Lpos hd) ha)
  rw [fractionAt,div_le_div_iff₀ (cell_pos hT n) hp]
  linarith only [hc,mul_le_mul_of_nonneg_left h ha.le]

theorem Param.fraction_limit (hT : HeightSolution L T) (hc : LowerChords p.t T)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fractionAt T x) atTop (𝓝 (piece p.t x)) := by
  let b := piece p.t (1-x)
  obtain ⟨ha,hb⟩ := p.piece_mem (complement_mem hx)
  have hp := add_pos (sub_pos.mpr hb) (mul_pos p.pos ha)
  have ht := ((p.integer_limit hT).const_mul L).mul_const b
  rw [p.fixed] at ht
  have hq := tendsto_const_nhds (x:=1-b) |>.div (ht.const_add (1-b)) hp.ne'
  rw [show (1-b)/(1-b+p.t*b) = piece p.t x from
    (div_eq_iff hp.ne').mpr (by rw [mul_comm]; exact (p.piece_balance x).symm)] at hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq ?_ ?_
  · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hc] with n hn
    exact (le_div_iff₀ (cell_pos hT n)).mpr (hn x hx)
  · filter_upwards [(tendsto_atTop_add_const_right atTop x
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually hc] with n hn
    have hh := hn (1-x) (complement_mem hx)
    rw [show n+x+(1-x) = (n:ℝ)+1 by ring] at hh
    exact p.upper_fraction hT hx n hh

end TetrationEnergy.Single.RealFixed
