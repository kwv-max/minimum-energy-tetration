import TetrationEnergy.Single.RealFixed.Shape.Fraction

/-! Uniqueness for continuous increasing real tetrations under the eventual chord condition. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L) {T U : ℝ → ℝ}

theorem Param.same_offset (hT : HeightSolution L T) (hU : HeightSolution L U)
    (ct : LowerChords p.t T) (cu : LowerChords p.t U)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (he : T x = U y) : x = y := by
  apply p.piece_strict.injective
  refine tendsto_nhds_unique ((p.fraction_limit hT ct hx).congr' ?_)
    (p.fraction_limit hU cu hy)
  filter_upwards with n
  have hn : T (n+1) = U (n+1) := by simpa using integer_same hT hU (n+1)
  rw [fractionAt,fractionAt,translate_same hT hU (by linarith [hx.1])
    (by linarith [hy.1]) he n,integer_same hT hU n,hn]

theorem Param.lower_chords_unique (hT : HeightSolution L T) (hU : HeightSolution L U)
    (ct : LowerChords p.t T) (cu : LowerChords p.t U) : EqOn T U (Ioi (-2)) := by
  have hc : EqOn T U (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|a
    · rw [← h,hT.zero,hU.zero]
    rcases hx.2.eq_or_lt with h|b
    · rw [h,hT.one,hU.one]
    have hr : T x ∈ Ioo (U 0) (U 1) := by
      rw [hU.zero,hU.one,← hT.zero,← hT.one]
      have hx0 : x ∈ Ioi (-2:ℝ) := (by linarith : -2 < x)
      exact ⟨hT.strict (by norm_num) hx0 a,hT.strict hx0 (by norm_num) b⟩
    have hs : Icc (0:ℝ) 1 ⊆ Ioi (-2:ℝ) := fun _ h => lt_of_lt_of_le (by norm_num) h.1
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc zero_le_one (hU.cont.mono hs)
      (Ioo_subset_Icc_self hr)
    have ha := hy.1.lt_of_ne (by rintro rfl; exact hr.1.ne he)
    have hb := hy.2.lt_of_ne (by rintro rfl; exact hr.2.ne he.symm)
    have hd := p.same_offset hT hU ct cu ⟨a,b⟩ ⟨ha,hb⟩ he.symm
    exact he.symm.trans (congrArg U hd.symm)
  have he : EqOn T U (Icc (-1) 0) := by
    intro x hx
    have h : -2 < x := by linarith [hx.1]
    have ho := hc (show x+1 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [hx.1,hx.2])
    rw [hT.step _ h,hU.step _ h] at ho
    exact mul_left_cancel₀ p.Lpos.ne' (exp_injective ho)
  exact (heightExtension_unique p.Lpos he hT.step).trans
    (heightExtension_unique p.Lpos (t:=U) (fun _ _ => rfl) hU.step).symm

end TetrationEnergy.Single.RealFixed
