import TetrationEnergy.Single.General.Index
import TetrationEnergy.Single.General.UpperShift

/-!
# The exact range of the exponent used to isolate the constant Laurent mode

This file proves an equivalence of real inequalities. It does not assume or
assert the holomorphic estimates of the separate written argument.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set
open private TetrationEnergy.Single.Fixed.end_poly
  TetrationEnergy.Single.Fixed.sPoly TetrationEnergy.Single.Fixed.cPoly
  from TetrationEnergy.Single.Fixed.FixedBounds

def weightGap (t : ℝ) : ℝ :=
  2*π / (1+(log (t/sin t)/t)^2) - t*(2-t/(2*π))

theorem weightGap_strictAnti : StrictAntiOn weightGap (Ioo 0 π) := by
  intro x hx y hy hxy
  have hp := div_pos (log_pos ((one_lt_div (sin_pos_of_mem_Ioo hx)).mpr (sin_lt hx.1))) hx.1
  have hh := pow_le_pow_left₀ hp.le (ell_div_strictMonoOn hx hy hxy).le 2
  have he : x*(2-x/(2*π)) < y*(2-y/(2*π)) := by
    have h := mul_pos (sub_pos.mpr hxy)
      (show 0 < 4*π-(x+y) by linarith only [hx.2,hy.2,pi_pos])
    field_simp
    nlinarith only [h]
  have hr : 2*π/(1+(log (y/sin y)/y)^2) ≤ 2*π/(1+(log (x/sin x)/x)^2) :=
    div_le_div_of_nonneg_left two_pi_pos.le (by positivity) (add_le_add le_rfl hh)
  unfold weightGap
  linarith only [he,hr]

theorem weightGap_continuous : ContinuousOn weightGap (Ioo 0 π) := by
  intro t ht
  have hs := sin_pos_of_mem_Ioo ht
  have hp := ht.1
  have ht' := div_pos hp hs
  unfold weightGap
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem weightGap_eq {L : ℝ} (h : Root L (θ L)) :
    weightGap (θ L) = θ L * (ν L-1-(β L).re) := by
  have ht := h.angle.1
  rw [weightGap,nu_eq,beta_re,ℓ]
  field_simp
  ring

namespace WeightCut

def left : ℝ := 2.71196165
def right : ℝ := 2.71196166

theorem left_mem : left ∈ Ioo (0:ℝ) π := by
  unfold left
  exact ⟨by norm_num,by linarith only [pi_gt_three]⟩

theorem right_mem : right ∈ Ioo (0:ℝ) π := by
  unfold right
  exact ⟨by norm_num,by linarith only [pi_gt_three]⟩

private theorem shift {t x y a b c d : ℝ}
    (h : Box (π-t) x y) (ha : End x a b c d)
    {a' b' c' d' : ℝ} (hb : End y a' b' c' d') :
    Box (sin t) a b' ∧ Box (-cos t) c' d := by
  have hi : Icc x y ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc (by linarith only [ha.pos,pi_pos]) (by linarith only [hb.top,pi_gt_three])
  have hm := strictMonoOn_sin.monotoneOn.mono hi
  have hd := strictAntiOn_cos.antitoneOn.mono
    (show Icc x y ⊆ Icc 0 π from Icc_subset_Icc ha.pos.le (by linarith only [hb.top,pi_gt_three]))
  have hxy := h.lo.trans h.hi
  have h0 : π-t ∈ Icc x y := ⟨h.lo,h.hi⟩
  rw [← sin_pi_sub t,← cos_pi_sub t]
  exact ⟨⟨ha.sine.pos,ha.sine.lo.trans (hm (left_mem_Icc.mpr hxy) h0 h.lo),
    (hm h0 (right_mem_Icc.mpr hxy) h.hi).trans hb.sine.hi⟩,
    ⟨hb.cosine.pos,hb.cosine.lo.trans (hd h0 (right_mem_Icc.mpr hxy) h.hi),
    (hd (left_mem_Icc.mpr hxy) h0 h.lo).trans ha.cosine.hi⟩⟩

private theorem left_trig :
    Box (sin left) 0.41653536884 0.41653536901 ∧
    Box (-cos left) 0.90911951158 0.90911951170 := by
  have a : End 0.4296310035 0.41653536884 0.41653536892 0.90911951162 0.90911951170 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  have b : End 0.4296310036 0.41653536893 0.41653536901 0.90911951158 0.90911951166 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  apply shift _ a b
  unfold left
  apply (Box.pi.sub (Box.point (show (0:ℝ) < 2.71196165 by norm_num)) (by norm_num)).enclose <;> norm_num

private theorem right_trig :
    Box (sin right) 0.41653535975 0.41653535992 ∧
    Box (-cos right) 0.90911951574 0.90911951586 := by
  have a : End 0.4296309935 0.41653535975 0.41653535983 0.90911951578 0.90911951586 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  have b : End 0.4296309936 0.41653535984 0.41653535992 0.90911951574 0.90911951582 := by
    apply TetrationEnergy.Single.Fixed.end_poly <;>
      norm_num [TetrationEnergy.Single.Fixed.cPoly,TetrationEnergy.Single.Fixed.sPoly]
  apply shift _ a b
  unfold right
  apply (Box.pi.sub (Box.point (show (0:ℝ) < 2.71196166 by norm_num)) (by norm_num)).enclose <;> norm_num

private theorem box_log_four {x a b c d : ℝ} (hx : Box x a b)
    (hr : Box (log (x/4)) c d) :
    Box (log x) (c+(0.6931471803+0.6931471803)) (d+(0.6931471808+0.6931471808)) := by
  have hb := hr.add (Box.logTwo.add Box.logTwo)
  rwa [log_div hx.positive.ne' (by norm_num),show log 4 = log 2 + log 2 by
    rw [← log_mul two_ne_zero two_ne_zero]; norm_num,sub_add_cancel] at hb

private theorem left_log : Box (log (left/sin left)) 1.873456129 1.873456132 := by
  have h := (Box.point left_mem.1).div left_trig.1
  have hc : Box (log (left/sin left/4)) 0.4871617690 0.4871617701 := by
    apply (h.div (Box.point (by norm_num : (0:ℝ) < 4))).logBound <;> norm_num [ePoly,left]
  apply (box_log_four h hc).enclose <;> norm_num

private theorem right_log : Box (log (right/sin right)) 1.873456154 1.873456158 := by
  have h := (Box.point right_mem.1).div right_trig.1
  have hc : Box (log (right/sin right/4)) 0.4871617945 0.4871617956 := by
    apply (h.div (Box.point (by norm_num : (0:ℝ) < 4))).logBound <;> norm_num [ePoly,right]
  apply (box_log_four h hc).enclose <;> norm_num

theorem left_pos : 0 < weightGap left := by
  have t := Box.point left_mem.1
  have x := (Box.two.mul Box.pi)
  have a := x.div (Box.one.add (left_log.div t).sq)
  have b := t.mul (Box.two.sub (t.div x) (by norm_num [left]))
  exact sub_pos.mpr (b.hi.trans_lt (lt_of_lt_of_le (by norm_num [left]) a.lo))

theorem right_neg : weightGap right < 0 := by
  have t := Box.point right_mem.1
  have x := (Box.two.mul Box.pi)
  have a := x.div (Box.one.add (right_log.div t).sq)
  have b := t.mul (Box.two.sub (t.div x) (by norm_num [right]))
  exact sub_neg.mpr (a.hi.trans_lt (lt_of_lt_of_le (by norm_num [right]) b.lo))


private theorem left_base : 2422.401 < exp (equation left) := by
  have h := (((Box.point left_mem.1).mul left_trig.2).div left_trig.1).lo
  rw [mul_neg,neg_div] at h
  have hs : (16:ℕ)*(0.487032167:ℝ) ≤ equation left := by
    have hq : (5.91905857:ℝ) ≤ -(left*cos left/sin left) :=
      le_trans (by norm_num [left]) h
    unfold equation
    linarith only [left_log.lo,hq]
  have he : (1.627478958:ℝ) ≤ exp 0.487032167 := by
    apply exp_lower <;> norm_num [ePoly]
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr hs)
  rw [exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) he 16)

private theorem right_base : exp (equation right) < 2422.403 := by
  have h := (((Box.point right_mem.1).mul right_trig.2).div right_trig.1).hi
  rw [mul_neg,neg_div] at h
  have hs : equation right ≤ (16:ℕ)*(0.487032185:ℝ) := by
    have hq : -(right*cos right/sin right) ≤ (5.91905879:ℝ) :=
      h.trans (by norm_num [right])
    unfold equation
    linarith only [right_log.hi,hq]
  have he : exp 0.487032185 ≤ (1.627478990:ℝ) := by
    apply exp_upper <;> norm_num [ePoly]
  refine lt_of_le_of_lt (exp_le_exp.mpr hs) ?_
  rw [exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le he 16) (by norm_num)

/-- The angular equation has just one solution on the whole principal branch. -/
theorem exists_unique : ∃! t, t ∈ Ioo (0:ℝ) π ∧ weightGap t = 0 := by
  have h : Icc left right ⊆ Ioo (0:ℝ) π := fun _ ht =>
    ⟨left_mem.1.trans_le ht.1,ht.2.trans_lt right_mem.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [left,right] : left ≤ right)
    (weightGap_continuous.mono h) (show 0 ∈ Icc (weightGap right) (weightGap left) from
      ⟨right_neg.le,left_pos.le⟩)
  exact ⟨t,⟨h ht,he⟩,fun _ hu => weightGap_strictAnti.injOn hu.1 (h ht) (hu.2.trans he.symm)⟩

def angle : ℝ := Classical.choose exists_unique.exists
def logBase : ℝ := exp (equation angle)
def base : ℝ := exp logBase

theorem angle_mem : angle ∈ Ioo (0:ℝ) π :=
  (Classical.choose_spec exists_unique.exists).1

theorem angle_gap : weightGap angle = 0 :=
  (Classical.choose_spec exists_unique.exists).2

theorem angle_bounds : angle ∈ Ioo (2.71196165:ℝ) 2.71196166 := by
  change angle ∈ Ioo left right
  exact ⟨(weightGap_strictAnti.lt_iff_gt angle_mem left_mem).mp (angle_gap.symm ▸ left_pos),
    (weightGap_strictAnti.lt_iff_gt right_mem angle_mem).mp (angle_gap.symm ▸ right_neg)⟩

theorem logBase_bounds : logBase ∈ Ioo (2422.401:ℝ) 2422.403 := by
  have ht : angle ∈ Ioo left right := angle_bounds
  exact ⟨left_base.trans (exp_lt_exp.mpr (equation_strict left_mem angle_mem ht.1)),
    (exp_lt_exp.mpr (equation_strict angle_mem right_mem ht.2)).trans right_base⟩

private theorem logTen : Box (log 10) 2.30258508 2.30258511 := by
  have hs : Box (log 1.25) 0.22314355 0.22314356 := by
    apply (Box.point (show (0:ℝ) < 1.25 by norm_num)).logBound <;> norm_num [ePoly]
  have h := hs.add (Box.logTwo.add (Box.logTwo.add Box.logTwo))
  rw [← log_mul two_ne_zero two_ne_zero,← log_mul two_ne_zero (by norm_num),
    ← log_mul (by norm_num) (by norm_num),
    show (1.25:ℝ)*(2*(2*2))=10 by norm_num] at h
  apply h.enclose <;> norm_num

theorem base_bounds : base ∈ Ioo ((1.08:ℝ)*10^1052) (1.09*10^1052) := by
  have ha : Box (log 1.08) 0.07696 0.07697 := by
    apply (Box.point (show (0:ℝ)<1.08 by norm_num)).logBound <;> norm_num [ePoly]
  have hb : Box (log 1.09) 0.08617 0.08618 := by
    apply (Box.point (show (0:ℝ)<1.09 by norm_num)).logBound <;> norm_num [ePoly]
  rw [mem_Ioo,base,← log_lt_iff_lt_exp (by positivity),← lt_log_iff_exp_lt (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  constructor
  · linarith only [logBase_bounds.1,ha.hi,logTen.hi]
  · linarith only [logBase_bounds.2,hb.lo,logTen.lo]

theorem gap_iff {a : ℝ} (ha : exp (1 / exp 1) < a) :
    (β (log a)).re < ν (log a) - 1 ↔ a < base := by
  have h := root_log_supercritical ha
  rw [← sub_pos,← mul_pos_iff_of_pos_left h.angle.1,← weightGap_eq h,
    ← angle_gap,weightGap_strictAnti.lt_iff_gt angle_mem h.angle,
    ← equation_strict.lt_iff_lt h.angle angle_mem,h.eq_log,log_lt_iff_lt_exp h.Lpos,
    log_lt_iff_lt_exp ((exp_pos _).trans ha)]
  rfl

theorem weight_exists_iff {a : ℝ} (ha : exp (1 / exp 1) < a) :
    (∃ A : ℝ, (β (log a)).re < A ∧ A < 1 ∧ A < ν (log a)-1) ↔ a < base := by
  rw [← gap_iff ha]
  constructor
  · rintro ⟨A,h,_,k⟩
    exact h.trans k
  · intro h
    have hd : (β (log a)).re < 1 := by
      rw [beta_re]
      exact sub_lt_self _ (div_pos (root_log_supercritical ha).angle.1 two_pi_pos)
    obtain ⟨A,p,q⟩ := exists_between (lt_min hd h)
    exact ⟨A,p,lt_min_iff.mp q⟩

end WeightCut
end TetrationEnergy.Single.Fixed
