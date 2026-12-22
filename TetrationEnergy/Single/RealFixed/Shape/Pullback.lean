import TetrationEnergy.Single.RealFixed.Shape.FractionsBound

/-! An elementary construction from integer towers, exponential interpolation and ordinary logarithms. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} {T : ℝ → ℝ} (p : Param L)

def node (L : ℝ) (n : ℕ) := (step L)^[n] 1

def pullback (L μ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (fun z : ℝ => log z/L)^[n]
    (node L n + piece μ x * (node L (n+1)-node L n))

theorem integer_node (ht : HeightSolution L T) (n : ℕ) : node L n = T n := by
  induction n with
  | zero => simp [node,ht.zero]
  | succ n ih =>
    have hn := Nat.cast_nonneg (α:=ℝ) n
    rw [node,Function.iterate_succ_apply',← node,ih,Nat.cast_add_one,ht.step _ (by linarith)]
    rfl

theorem undo (hl : 0 < L) (ht : HeightSolution L T) (hx : -2 < x) (n : ℕ) :
    (fun z : ℝ => log z/L)^[n] (T (n+x)) = T x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := Nat.cast_nonneg (α:=ℝ) n
    rw [Nat.cast_add_one,add_right_comm,ht.step _ (by linarith),Function.iterate_succ_apply]
    simpa only [log_exp,mul_div_cancel_left₀ _ hl.ne'] using ih

theorem pullback_eq (hl : 0 < L) (ht : HeightSolution L T)
    {μ : ℝ} {n : ℕ} (hy : -2 < y)
    (he : T (n+y) = T n + piece μ x * (T (n+1) - T n)) :
    pullback L μ n x = T y := by
  rw [pullback,integer_node ht,integer_node ht,Nat.cast_add_one,← he]
  exact undo hl ht hy n

theorem Param.match_sample (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    ∃ y ∈ Ioo (0:ℝ) 1, pullback L p.t n x = p.tower y ∧
      fractionAt p.tower y n = piece p.t x := by
  have h₀ := Nat.cast_nonneg (α:=ℝ) n
  let z := p.tower n + piece p.t x * (p.tower (n+1) - p.tower n)
  have hp := cell_pos (T:=p.tower) p.real_tower.1 n
  obtain ⟨ha,hb⟩ := p.piece_mem hx
  have hz : z ∈ Ioo (p.tower (n+0:ℝ)) (p.tower (n+1)) := by
    rw [add_zero]
    exact ⟨lt_add_of_pos_right _ (mul_pos ha hp),by
      unfold z; linarith only [mul_lt_of_lt_one_left hp hb]⟩
  have hc : ContinuousOn (fun y => p.tower (n+y)) (Icc (0:ℝ) 1) := by
    intro y hy
    have hd := p.tower_diff (by linarith [hy.1] : -2 < n+y)
    exact (hd.continuousAt.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc zero_le_one hc (Ioo_subset_Icc_self hz)
  have hu := hy.1.lt_of_ne (by rintro rfl; exact hz.1.ne he)
  have hv := hy.2.lt_of_ne (by rintro rfl; exact hz.2.ne he.symm)
  refine ⟨y,⟨hu,hv⟩,pullback_eq p.Lpos p.real_tower.1 (by linarith : -2 < y) he,?_⟩
  change p.tower (n+y) = z at he
  rw [fractionAt,he]
  unfold z
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hp.ne']

theorem Param.pullback_error (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ p.tower x - pullback L p.t n x ∧
    p.tower x - pullback L p.t n x ≤ tipGap p n := by
  rcases hx.1.eq_or_lt with h|ha
  · subst x
    have he : pullback L p.t n 0 = p.tower 0 := by
      apply pullback_eq p.Lpos (T:=p.tower) p.real_tower.1 (by norm_num)
      simp
    rw [he,sub_self]
    exact ⟨le_rfl,(p.gap_pos n).le⟩
  rcases hx.2.eq_or_lt with h|hb
  · subst x
    have he : pullback L p.t n 1 = p.tower 1 := by
      apply pullback_eq p.Lpos (T:=p.tower) p.real_tower.1 (by norm_num)
      rw [p.piece_one,one_mul,add_sub_cancel]
    rw [he,sub_self]
    exact ⟨le_rfl,(p.gap_pos n).le⟩
  obtain ⟨y,hy,he,hf⟩ := p.match_sample ⟨ha,hb⟩ n
  obtain ⟨h₁,h₂⟩ := p.actual_fraction hy n
  rw [hf] at h₁ h₂
  have hxy := p.piece_strict.le_iff_le.mp h₁
  rw [he]
  refine ⟨sub_nonneg.mpr (p.real_tower.1.strict.monotoneOn
    (show -2 < y by linarith [hy.1]) (show -2 < x by linarith) hxy),
    (p.tower_lip hy.1.le hxy).trans ?_⟩
  apply le_of_mul_le_mul_left _ p.pos
  refine (p.piece_steep hxy hb.le).trans ?_
  have hu := mul_le_of_le_one_right (p.gap_pos (n+1)).le (p.piece_mem ⟨ha,hb⟩).2.le
  linarith only [h₂,hu,p.gap_contract n]

end TetrationEnergy.Single.RealFixed
