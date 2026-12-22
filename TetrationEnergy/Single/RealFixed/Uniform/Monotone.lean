import TetrationEnergy.Single.RealFixed.Global

/-! The selected real velocity decreases strictly, including in the parabolic case. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set Filter Topology Welding Recover
variable {L x y : ℝ} (p : Param L)

theorem Param.u_next_le (hx : x ∈ Ico (0:ℝ) 1) : p.u (p.F x) ≤ p.u x := by
  rw [p.julia hx]
  exact mul_le_of_le_one_left (p.u_pos hx).le (mul_le_one₀ p.small
    (p.F_pos _).le (p.F_mem hx.2).2.le)

theorem Param.tip_slope : derivWithin p.u (Icc 0 1) 1 ≤ 0 := by
  have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := left_mem_Ico.mpr zero_lt_one
  have hh := p.F_growth zero_lt_one
  apply le_of_tendsto (p.chord_limit p.u_c1 hz (p.F_mem zero_lt_one) hh)
  filter_upwards with n
  have he : p.F^[n] (p.F 0) = p.F (p.F^[n] 0) :=
    (Function.iterate_succ_apply p.F n 0).symm.trans (Function.iterate_succ_apply' p.F n 0)
  rw [chord,he]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (p.u_next_le (p.iter_mem hz n)))
    (sub_nonneg.mpr (p.F_growth (p.iter_mem hz n).2).le)

theorem Param.u_anti (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (hxy : x < y) : p.u y ≤ p.u x := by
  by_contra! hu
  let c := p.u y - p.u x
  have hc : 0 < c := sub_pos.mpr hu
  have hb (n : ℕ) : c * (p.F^[n] y - p.F^[n] x) ≤ p.u (p.F^[n] y) - p.u (p.F^[n] x) := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact mul_le_of_le_one_right hc.le (by linarith [hx.1,hy.2])
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        p.julia (p.iter_mem hy n),p.julia (p.iter_mem hx n)]
      refine (mul_le_mul_of_nonneg_left (p.F_secant _ _) hc.le).trans ?_
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left ih (mul_pos p.pos (p.F_pos _)).le).trans ?_
      rw [mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p.F_strict (p.F_strict.iterate n hxy)).le p.pos.le)
        (p.u_pos (p.iter_mem hx n)).le) _
  have hlim : c ≤ derivWithin p.u (Icc 0 1) 1 := by
    apply ge_of_tendsto (p.chord_limit p.u_c1 hx hy hxy)
    exact Eventually.of_forall fun n =>
      (le_div_iff₀ (sub_pos.mpr (p.F_strict.iterate n hxy))).mpr (hb n)
  exact hc.not_ge (hlim.trans p.tip_slope)

theorem Param.u_decreases : StrictAntiOn p.u (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,hxy.trans_le hy.2⟩
  rcases hy.2.eq_or_lt with he|ht
  · rw [he,p.u_tip]; exact p.u_pos hx'
  have hy' : y ∈ Ico (0:ℝ) 1 := ⟨hy.1,ht⟩
  have hn := p.u_anti (p.F_mem hx'.2) (p.F_mem ht) (p.F_strict hxy)
  rw [p.julia hx',p.julia hy'] at hn
  exact lt_of_not_ge fun h => hn.not_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (mul_lt_mul_of_pos_left (p.F_strict hxy) p.pos) h
    (mul_pos p.pos (p.F_pos _)).le (p.u_pos hy'))

theorem Param.decreases : StrictAntiOn p.speed (Icc (0:ℝ) (exp p.t)) :=
  fun _ hx _ hy hxy => p.u_decreases (p.shrink hx) (p.shrink hy)
    (div_lt_div_of_pos_right hxy (exp_pos _))

theorem Param.unit_speed : Speed L 1 p.speed := by
  have he := p.speed_regular.2.2 0 (left_mem_Icc.mpr (exp_pos _).le)
  rw [mul_zero,exp_zero,p.speed_regular.2.1,mul_one,mul_one] at he
  have h : AntitoneOn p.speed (Icc (0:ℝ) 1) :=
    p.decreases.antitoneOn.mono (Icc_subset_Icc_right p.p_gt.le)
  exact ⟨p.Lpos,p.speed_analytic.continuousOn,
    fun _ hx => he.symm.le.trans (h hx (right_mem_Icc.mpr zero_le_one) hx.2),
    fun _ hx => (h (left_mem_Icc.mpr zero_le_one) hx hx.1).trans p.speed_regular.2.1.le⟩

end TetrationEnergy.Single.RealFixed
