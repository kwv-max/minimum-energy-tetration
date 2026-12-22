import TetrationEnergy.Single.General.WeightCut

/-!
# The second exponent threshold after removing affine endpoint values

Only the parameter inequalities are formalized here. The trace cancellation
and the new boundary estimates are separate mathematical arguments.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set
open private TetrationEnergy.Single.Fixed.end_poly
  TetrationEnergy.Single.Fixed.sPoly TetrationEnergy.Single.Fixed.cPoly
  from TetrationEnergy.Single.Fixed.FixedBounds
open private TetrationEnergy.Single.Fixed.WeightCut.shift
  TetrationEnergy.Single.Fixed.WeightCut.box_log_four
  TetrationEnergy.Single.Fixed.WeightCut.logTen
  from TetrationEnergy.Single.General.WeightCut

namespace TraceCut

def gap (t : ℝ) : ℝ :=
  2*π / (1+(log (t/sin t)/t)^2) - t*1.5

theorem gap_strictAnti : StrictAntiOn gap (Ioo 0 π) := by
  intro x hx y hy hxy
  have hp := div_pos (log_pos ((one_lt_div (sin_pos_of_mem_Ioo hx)).mpr (sin_lt hx.1))) hx.1
  have hh := pow_le_pow_left₀ hp.le (ell_div_strictMonoOn hx hy hxy).le 2
  have hr : 2*π/(1+(log (y/sin y)/y)^2) ≤ 2*π/(1+(log (x/sin x)/x)^2) :=
    div_le_div_of_nonneg_left two_pi_pos.le (by positivity) (add_le_add le_rfl hh)
  unfold gap
  linarith only [hr,hxy]

theorem gap_continuous : ContinuousOn gap (Ioo 0 π) := by
  intro t ht
  have hs := sin_pos_of_mem_Ioo ht
  have hp := ht.1
  have ht' := div_pos hp hs
  unfold gap
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem gap_eq {L : ℝ} (h : Root L (θ L)) :
    gap (θ L) = θ L * (ν L-1-1/2) := by
  have ht := h.angle.1
  rw [gap,nu_eq,ℓ]
  field_simp
  ring

def left : ℝ := 2.75457096
def right : ℝ := 2.75457097

theorem left_mem : left ∈ Ioo (0:ℝ) π := by
  unfold left
  exact ⟨by norm_num,by linarith only [pi_gt_three]⟩

theorem right_mem : right ∈ Ioo (0:ℝ) π := by
  unfold right
  exact ⟨by norm_num,by linarith only [pi_gt_three]⟩

private theorem left_trig :
    Box (sin left) 0.37743207030 0.37743207047 ∧
    Box (-cos left) 0.92603727362 0.92603727374 := by
  have a : End 0.3870216935 0.37743207030 0.37743207038 0.92603727366 0.92603727374 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  have b : End 0.3870216936 0.37743207039 0.37743207047 0.92603727362 0.92603727370 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  apply TetrationEnergy.Single.Fixed.WeightCut.shift _ a b
  unfold left
  apply (Box.pi.sub (Box.point (show (0:ℝ) < 2.75457096 by norm_num)) (by norm_num)).enclose <;> norm_num

private theorem right_trig :
    Box (sin right) 0.37743206104 0.37743206121 ∧
    Box (-cos right) 0.92603727740 0.92603727751 := by
  have a : End 0.3870216835 0.37743206104 0.37743206111 0.92603727744 0.92603727751 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  have b : End 0.3870216836 0.37743206113 0.37743206121 0.92603727740 0.92603727747 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  apply TetrationEnergy.Single.Fixed.WeightCut.shift _ a b
  unfold right
  apply (Box.pi.sub (Box.point (show (0:ℝ) < 2.75457097 by norm_num)) (by norm_num)).enclose <;> norm_num

private theorem logFive : Box (log 5) 1.609437911 1.609437914 := by
  have hs : Box (log (5/4)) 0.2231435511 0.2231435516 := by
    apply ((Box.point (by norm_num : (0:ℝ)<5)).div
      (Box.point (by norm_num : (0:ℝ)<4))).logBound <;> norm_num [ePoly]
  apply (TetrationEnergy.Single.Fixed.WeightCut.box_log_four (Box.point (by norm_num : (0:ℝ)<5)) hs).enclose <;> norm_num

private theorem left_log : Box (log (left/sin left)) 1.987626369 1.987626374 := by
  have h := (Box.point left_mem.1).div left_trig.1
  have hc : Box (log (left/sin left/5)) 0.3781884585 0.3781884596 := by
    apply (h.div (Box.point (by norm_num : (0:ℝ) < 5))).logBound <;> norm_num [ePoly,left]
  have hb := hc.add logFive
  rw [log_div h.positive.ne' (by norm_num),sub_add_cancel] at hb
  apply hb.enclose <;> norm_num

private theorem right_log : Box (log (right/sin right)) 1.987626397 1.987626402 := by
  have h := (Box.point right_mem.1).div right_trig.1
  have hc : Box (log (right/sin right/5)) 0.3781884867 0.3781884878 := by
    apply (h.div (Box.point (by norm_num : (0:ℝ) < 5))).logBound <;> norm_num [ePoly,right]
  have hb := hc.add logFive
  rw [log_div h.positive.ne' (by norm_num),sub_add_cancel] at hb
  apply hb.enclose <;> norm_num

theorem left_pos : 0 < gap left := by
  have t := Box.point left_mem.1
  have a := (Box.two.mul Box.pi).div (Box.one.add (left_log.div t).sq)
  exact sub_pos.mpr (lt_of_lt_of_le (by norm_num [left]) a.lo)

theorem right_neg : gap right < 0 := by
  have t := Box.point right_mem.1
  have a := (Box.two.mul Box.pi).div (Box.one.add (right_log.div t).sq)
  exact sub_neg.mpr (a.hi.trans_lt (by norm_num [right]))

private theorem left_base : 6285.635 < exp (equation left) := by
  have h := (((Box.point left_mem.1).mul left_trig.2).div left_trig.1).lo
  rw [mul_neg,neg_div] at h
  have hs : (16:ℕ)*(0.546626395:ℝ) ≤ equation left := by
    have hq : (6.75839596:ℝ) ≤ -(left*cos left/sin left) :=
      le_trans (by norm_num [left]) h
    unfold equation
    linarith only [left_log.lo,hq]
  have he : (1.727415555:ℝ) ≤ exp 0.546626395 := by
    apply exp_lower <;> norm_num [ePoly]
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr hs)
  rw [exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) he 16)

private theorem right_base : exp (equation right) < 6285.639 := by
  have h := (((Box.point right_mem.1).mul right_trig.2).div right_trig.1).hi
  rw [mul_neg,neg_div] at h
  have hs : equation right ≤ (16:ℕ)*(0.546626413:ℝ) := by
    have hq : -(right*cos right/sin right) ≤ (6.75839619:ℝ) :=
      h.trans (by norm_num [right])
    unfold equation
    linarith only [right_log.hi,hq]
  have he : exp 0.546626413 ≤ (1.727415596:ℝ) := by
    apply exp_upper <;> norm_num [ePoly]
  refine lt_of_le_of_lt (exp_le_exp.mpr hs) ?_
  rw [exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le he 16) (by norm_num)

/-- The angular equation has just one solution on the whole principal branch. -/
theorem exists_unique : ∃! t, t ∈ Ioo (0:ℝ) π ∧ gap t = 0 := by
  have h : Icc left right ⊆ Ioo (0:ℝ) π := fun _ ht =>
    ⟨left_mem.1.trans_le ht.1,ht.2.trans_lt right_mem.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [left,right] : left ≤ right)
    (gap_continuous.mono h) (show 0 ∈ Icc (gap right) (gap left) from
      ⟨right_neg.le,left_pos.le⟩)
  exact ⟨t,⟨h ht,he⟩,fun _ hu => gap_strictAnti.injOn hu.1 (h ht) (hu.2.trans he.symm)⟩

def angle : ℝ := Classical.choose exists_unique.exists
def logBase : ℝ := exp (equation angle)
def base : ℝ := exp logBase

theorem angle_mem : angle ∈ Ioo (0:ℝ) π :=
  (Classical.choose_spec exists_unique.exists).1

theorem angle_gap : gap angle = 0 :=
  (Classical.choose_spec exists_unique.exists).2

theorem angle_bounds : angle ∈ Ioo (2.75457096:ℝ) 2.75457097 := by
  change angle ∈ Ioo left right
  exact ⟨(gap_strictAnti.lt_iff_gt angle_mem left_mem).mp (angle_gap.symm ▸ left_pos),
    (gap_strictAnti.lt_iff_gt right_mem angle_mem).mp (angle_gap.symm ▸ right_neg)⟩

theorem logBase_bounds : logBase ∈ Ioo (6285.635:ℝ) 6285.639 := by
  have ht : angle ∈ Ioo left right := angle_bounds
  exact ⟨left_base.trans (exp_lt_exp.mpr (equation_strict left_mem angle_mem ht.1)),
    (exp_lt_exp.mpr (equation_strict angle_mem right_mem ht.2)).trans right_base⟩

theorem base_bounds : base ∈ Ioo ((6.5:ℝ)*10^2729) (6.6*10^2729) := by
  have ha : Box (log 6.5) 1.8718 1.87181 := by
    have h : Box (log (6.5/4)) 0.485507 0.485508 := by
      apply ((Box.point (by norm_num : (0:ℝ)<6.5)).div
        (Box.point (by norm_num : (0:ℝ)<4))).logBound <;> norm_num [ePoly]
    apply (TetrationEnergy.Single.Fixed.WeightCut.box_log_four (Box.point (by norm_num : (0:ℝ)<6.5)) h).enclose <;> norm_num
  have hb : Box (log 6.6) 1.88706 1.88708 := by
    have h : Box (log (6.6/4)) 0.500775 0.500776 := by
      apply ((Box.point (by norm_num : (0:ℝ)<6.6)).div
        (Box.point (by norm_num : (0:ℝ)<4))).logBound <;> norm_num [ePoly]
    apply (TetrationEnergy.Single.Fixed.WeightCut.box_log_four (Box.point (by norm_num : (0:ℝ)<6.6)) h).enclose <;> norm_num
  rw [mem_Ioo,base,← log_lt_iff_lt_exp (by positivity),← lt_log_iff_exp_lt (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  constructor
  · linarith only [logBase_bounds.1,ha.hi,TetrationEnergy.Single.Fixed.WeightCut.logTen.hi]
  · linarith only [logBase_bounds.2,hb.lo,TetrationEnergy.Single.Fixed.WeightCut.logTen.lo]

theorem gap_iff {a : ℝ} (ha : exp (1 / exp 1) < a) :
    (1:ℝ)/2 < ν (log a) - 1 ↔ a < base := by
  have h := root_log_supercritical ha
  rw [← sub_pos,← mul_pos_iff_of_pos_left h.angle.1,← gap_eq h,
    ← angle_gap,gap_strictAnti.lt_iff_gt angle_mem h.angle,
    ← equation_strict.lt_iff_lt h.angle angle_mem,h.eq_log,log_lt_iff_lt_exp h.Lpos,
    log_lt_iff_lt_exp ((exp_pos _).trans ha)]
  rfl

theorem weight_exists_iff {a : ℝ} (ha : exp (1 / exp 1) < a) :
    (∃ A : ℝ, 1/2 < A ∧ A < (β (log a)).re ∧ A < ν (log a)-1) ↔ a < base := by
  rw [← gap_iff ha]
  constructor
  · rintro ⟨A,h,_,k⟩
    exact h.trans k
  · intro h
    have hd : (1:ℝ)/2 < (β (log a)).re := by
      rw [beta_re]
      have hl := (div_lt_iff₀ two_pi_pos).mpr
        (show θ (log a) < 1/2 * (2*π) by linarith only [(root_log_supercritical ha).angle.2])
      linarith only [hl]
    obtain ⟨A,p,q⟩ := exists_between (lt_min hd h)
    exact ⟨A,p,lt_min_iff.mp q⟩

theorem wider : WeightCut.base < base := by
  rw [WeightCut.base,base,exp_lt_exp]
  exact WeightCut.logBase_bounds.2.trans (lt_of_lt_of_le (by norm_num) logBase_bounds.1.le)

end TraceCut
end TetrationEnergy.Single.Fixed
