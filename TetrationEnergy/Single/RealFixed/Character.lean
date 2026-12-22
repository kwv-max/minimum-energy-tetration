import TetrationEnergy.Single.RealFixed.Secants
import TetrationEnergy.Single.RealFixed.Uniqueness

/-! The normalized real solution in the original x variable, up to and including its first fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Set Filter Topology
variable {L x : ℝ} (b : Param L)

theorem Param.u_pos (hx : x ∈ Ico (0:ℝ) 1) : 0 < b.u x :=
  b.positive b.u_c1 (fun _ h => b.julia h) b.u_zero hx

theorem Param.F_one : b.F 1 = 1 := by simp [Param.F]

theorem Param.u_tip : b.u 1 = 0 := by
  have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := left_mem_Ico.mpr zero_lt_one
  have he (n : ℕ) : b.u ((b.F)^[n] 0) ≤ 1 - (b.F)^[n] 0 := by
    induction n with
    | zero => simp [b.u_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply',b.julia (b.iter_mem hz n)]
      have h := b.F_secant 1 ((b.F)^[n] 0)
      rw [b.F_one] at h
      refine (mul_le_mul_of_nonneg_left ih (mul_pos b.pos (b.F_pos _)).le).trans ?_
      linarith only [h]
  have ht : Tendsto (fun n => (b.F)^[n] 0) atTop (𝓝[Icc (0:ℝ) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨b.iter_tendsto hz,Eventually.of_forall fun n =>
      Ico_subset_Icc_self (b.iter_mem hz n)⟩
  have hu := (b.u_c1.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht
  have hv := le_of_tendsto_of_tendsto hu (tendsto_const_nhds.sub
    (b.iter_tendsto hz)) (Eventually.of_forall he)
  rw [sub_self] at hv
  exact hv.antisymm (ge_of_tendsto hu (Eventually.of_forall fun n =>
    (b.u_pos (b.iter_mem hz n)).le))

def Regular (L p : ℝ) (h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 h (Icc 0 p) ∧ h 0 = 1 ∧
    ∀ x ∈ Icc (0:ℝ) p, h (exp (L*x)) = L*exp (L*x) * h x

theorem Param.p_gt : 1 < exp b.t := one_lt_exp_iff.mpr b.pos

theorem Param.p_fixed : exp (L * exp b.t) = exp b.t := congrArg exp b.fixed

theorem Param.rescale (z : ℝ) : exp b.t * b.F z = exp (L * (exp b.t * z)) := by
  rw [Param.F,← exp_add,← mul_assoc,b.fixed]
  congr 1
  ring

theorem Param.before (hx : x < exp b.t) : x < exp (L*x) := by
  have h := b.F_growth ((div_lt_one (exp_pos _)).mpr hx)
  have he := mul_lt_mul_of_pos_left h (exp_pos b.t)
  rwa [b.rescale,mul_div_cancel₀ _ (exp_pos _).ne'] at he

theorem Param.shrink (hx : x ∈ Icc (0:ℝ) (exp b.t)) : x/exp b.t ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hx.1 (exp_pos _).le,(div_le_one (exp_pos _)).mpr hx.2⟩

theorem Param.stretch (hx : x ∈ Icc (0:ℝ) 1) : exp b.t * x ∈ Icc (0:ℝ) (exp b.t) :=
  ⟨mul_nonneg (exp_pos _).le hx.1,mul_le_of_le_one_right (exp_pos _).le hx.2⟩

theorem Param.speed_pos (hx : x ∈ Ico (0:ℝ) (exp b.t)) : 0 < b.speed x :=
  b.u_pos ⟨div_nonneg hx.1 (exp_pos _).le,(div_lt_one (exp_pos _)).mpr hx.2⟩

theorem Param.speed_tip : b.speed (exp b.t) = 0 := by
  rw [Param.speed,div_self (exp_pos _).ne',b.u_tip]

theorem Param.speed_regular : Regular L (exp b.t) b.speed := by
  refine ⟨b.u_c1.comp (contDiffOn_id.div_const _) (fun _ hx => b.shrink hx),?_,?_⟩
  · simp [Param.speed,b.u_zero]
  intro x hx
  rcases hx.2.eq_or_lt with he|he
  · subst x; rw [b.p_fixed,b.speed_tip,mul_zero]
  have h := b.julia (show x / exp b.t ∈ Ico (0:ℝ) 1 from
    ⟨(b.shrink hx).1,(div_lt_one (exp_pos _)).mpr he⟩)
  have hr := b.rescale (x/exp b.t)
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at hr
  rw [← hr,Param.speed,Param.speed,mul_div_cancel_left₀ _ (exp_pos _).ne',h,
    ← mul_assoc L,b.fixed]

theorem Param.speed_unique {h : ℝ → ℝ} (hh : Regular L (exp b.t) h) :
    EqOn h b.speed (Icc 0 (exp b.t)) := by
  let v := fun z => h (exp b.t * z)
  have hv : Law b v := by
    intro z hz
    unfold v
    rw [b.rescale,hh.2.2 _ (b.stretch (Ico_subset_Icc_self hz)),← b.rescale,← mul_assoc L,b.fixed]
  have vc : ContDiffOn ℝ 1 v (Icc 0 1) :=
    hh.1.comp (contDiffOn_const.mul contDiffOn_id) (fun _ hz => b.stretch hz)
  have he := b.unique vc hv (by simpa [v] using hh.2.1) b.u_c1
    (fun _ hx => b.julia hx) b.u_zero
  intro x hx
  have h' := he (b.shrink hx)
  unfold v at h'
  rwa [mul_div_cancel₀ _ (exp_pos _).ne'] at h'

end TetrationEnergy.Single.RealFixed
