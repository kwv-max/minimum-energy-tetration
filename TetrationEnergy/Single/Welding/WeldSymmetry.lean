import TetrationEnergy.Single.Welding.WeldFixed

/-! Reflection follows from uniqueness. The jump relation holds for
the entire continuous integral on a closed vertical fiber. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real ComplexConjugate

variable {b : Box} {L h0 e : ℝ} {u : Cb}

def mirror (u : Cb) : Cb :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => conj (u (-x)),by fun_prop⟩ (‖u‖+‖u‖)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (by simpa using add_le_add (u.norm_coe_le_norm (-x)) (u.norm_coe_le_norm (-y))))

@[simp] theorem mirror_apply (u : Cb) (x : ℝ) : mirror u x = conj (u (-x)) := rfl

theorem mirror_box (hu : mapsBox b u) : mapsBox b (mirror u) := fun x => by
  simpa using hu (-x)

theorem K_conj {z : ℂ} (hz : 0 < z.re) : K (conj z) = conj (K z) := by
  unfold K
  rw [← log_conj _ (slitPlane_arg_ne_pi (slit_kernel hz)),map_sub,map_one,← exp_conj,map_neg]

theorem path_mirror (u : Cb) (x : ℝ) : path (mirror u) x = -conj (path u (-x)) := by
  have hk (s t : ℝ) : (∫ r in s..t, conj (exp (u r))) = conj (∫ r in s..t, exp (u r)) := by
    rw [intervalIntegral,intervalIntegral,map_sub,integral_conj,integral_conj]
  simp only [path,mirror_apply,exp_conj]
  rw [intervalIntegral.integral_comp_neg (fun r => conj (exp (u r))),neg_zero,
      intervalIntegral.integral_symm,hk]

theorem flip_mirror (r : ℝ) (z : ℂ) (hr : r ≠ 0) :
    flip (-r) (conj z) = -conj (flip r z) := by
  rcases lt_or_gt_of_ne hr with hr|hr
  · simp [flip,hr.le,not_le.mpr hr]
  · simp [flip,hr.le,not_le.mpr (neg_neg_of_pos hr)]

theorem jump_mirror (u : Cb) (x y r : ℝ) (hr : r ≠ 0) :
    jump (mirror u) x y (-r) = conj (jump u (-x) y r) := by
  rw [jump,jump,path_mirror,path_mirror,show -(x + -r) = -x+r by ring]
  unfold flip
  rcases lt_or_gt_of_ne hr with hl|hl
  · simp only [if_pos (neg_nonneg.mpr hl.le),if_neg (not_le.mpr hl),map_neg,map_add,
      map_sub,map_mul,conj_ofReal,conj_I]
    ring
  · simp only [if_neg (not_le.mpr (neg_neg_of_pos hl)),if_pos hl.le,map_add,
      map_sub,map_mul,conj_ofReal,conj_I]
    ring

theorem lin_mirror (L : ℝ) (u : Cb) (x : ℝ) :
    lin L (mirror u) x = -conj (lin L u (-x)) := by
  rw [lin,lin,← integral_neg_eq_self (linearTerm L (mirror u) x),← integral_conj,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_diff (-x)] with t ht
  rw [linearTerm,linearTerm,show -t-x = -(t- -x) by ring,J_even,mirror_apply,neg_neg,exp_conj,
    ← conj_ofReal (J L t),← map_mul,flip_mirror _ _ (sub_ne_zero.mpr ht),conj_ofReal]

theorem log_mirror (hu : mapsBox b u) (L x y : ℝ) :
    logPart L (mirror u) x y = -conj (logPart L u (-x) y) := by
  rw [logPart,logPart,← integral_neg_eq_self (logTerm L (mirror u) x y),← integral_conj,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_diff 0] with r hr
  rw [logTerm,logTerm,show x + -r = -(-x+r) by ring,Jprime_odd,jump_mirror _ _ _ _ hr,
    K_conj ((mul_pos b.pos (abs_pos.mpr hr)).trans_le (jump_re hu _ _ _)),
    ofReal_neg,neg_mul,map_mul,conj_ofReal]

theorem H_mirror (hu : mapsBox b u) (L h0 e x y : ℝ) :
    H L h0 e (mirror u) x y = conj (H L h0 e u (-x) y) := by
  rw [H,H,lin_mirror,log_mirror hu]
  unfold scale
  simp [center,J_even,map_ofNat]
  ring

theorem Solves.symmetric (h : Certificate L) (he : |e| = 1) (hb : Bounds b h0)
    (hu : Solves b L h0 e u) (x : ℝ) : u (-x) = conj (u x) := by
  have hm : Solves b L h0 e (mirror u) := by
    refine ⟨mirror_box hu.1,fun t => ?_⟩
    rw [step,H_mirror hu.1,← step,hu.2,mirror_apply]
  have hh := (unique_solution h he hb).unique hm hu
  simpa using (congrArg (fun w : Cb => w (-x)) hh).symm

theorem K_period (z : ℂ) {e : ℝ} (he : |e| = 1) :
    K (z + ((2*π*e : ℝ):ℂ)*I) = K z := by
  have h : exp (-(((2*π*e : ℝ):ℂ)*I)) = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
    · rw [exp_neg]
      simp [exp_two_pi_mul_I]
    · simp [exp_two_pi_mul_I]
  rw [K,K,neg_add,exp_add,h,mul_one]

theorem H_jump (L h0 : ℝ) (he : |e| = 1) (u : Cb) (x : ℝ) :
    H L h0 e u x (2*π*e) = H L h0 e u x 0 + J L x := by
  have hl : logPart L u x (2*π*e) = logPart L u x 0 := by
    apply integral_congr_ae
    apply ae_of_all
    intro r
    simp only [logTerm,jump,ofReal_zero,zero_mul,add_zero,flip]
    split
    · rw [K_period _ he]
    · rw [neg_add,← neg_mul,← ofReal_neg,← mul_neg,K_period _ (by rwa [abs_neg])]
  have hc : center L h0 e x (2*π*e) = center L h0 e x 0 + J L x := by
    have he2 : e*(2*π*e) = 2*π := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl <;> ring
    rw [center,center,he2,div_self (by positivity)]
    ring
  rw [H,H,hl,hc,ofReal_add]
  ring

end TetrationEnergy.Single.Weld
