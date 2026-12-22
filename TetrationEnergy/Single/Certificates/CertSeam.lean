import TetrationEnergy.Single.Certificates.CertCurvature

/-! Weighted bounds for the differentiated real seam. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

noncomputable section

def weight (x : ℝ) := min 1 (4*exp (-0.60*x))

theorem weight_pos (x : ℝ) : 0 < weight x := by unfold weight; positivity

theorem weight_le (x : ℝ) : weight x ≤ 1 := min_le_left _ _

theorem weight_anti : Antitone weight := by
  intro x y h
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by norm_num))) (by norm_num))

def gap (L x : ℝ) := slopeF (a L x) - slopeF (b L x)
def bend (L x : ℝ) := curvature (a L x) + curvature (b L x)

def J2 (L x : ℝ) := velocity L x * ((1-2*p x)*gap L x - velocity L x*bend L x)

def J3 (L x : ℝ) := velocity L x *
  (((1-2*p x)^2-2*p x*(1-p x))*gap L x - 3*velocity L x*(1-2*p x)*bend L x -
    velocity L x^2*(deriv curvature (a L x) - deriv curvature (b L x)))

variable {L : ℝ}

private theorem vel_deriv (L x : ℝ) :
    HasDerivAt (velocity L) (velocity L x * (1-2*p x)) x := by
  have hd := ((p_deriv x).const_mul (θ L)).fun_mul ((p_deriv x).const_sub 1)
  refine hd.congr_deriv ?_
  rw [velocity]
  ring

private theorem gap_deriv (h : Certificate L) (x : ℝ) :
    HasDerivAt (gap L) (-velocity L x*bend L x) x := by
  have ha := (slopeF_deriv (h.a_half x)).comp x (a_deriv L x)
  have hb := (slopeF_deriv (h.b_half x)).comp x (b_deriv L x)
  refine (ha.fun_sub hb).congr_deriv ?_
  rw [bend]
  ring

private theorem bend_deriv (h : Certificate L) (x : ℝ) :
    HasDerivAt (bend L)
      (velocity L x * (deriv curvature (a L x) - deriv curvature (b L x))) x := by
  have ha := (curvature_deriv (h.a_half x)).differentiableAt.hasDerivAt.comp x (a_deriv L x)
  have hb := (curvature_deriv (h.b_half x)).differentiableAt.hasDerivAt.comp x (b_deriv L x)
  refine (ha.fun_add hb).congr_deriv ?_
  ring

private theorem Jprime_deriv (h : Certificate L) (x : ℝ) :
    HasDerivAt (Jprime L) (J2 L x) x := by
  refine ((vel_deriv L x).fun_mul (gap_deriv h x)).congr_deriv ?_
  rw [J2]
  ring

private theorem J2_deriv (h : Certificate L) (x : ℝ) : HasDerivAt (J2 L) (J3 L x) x := by
  have hf := (((p_deriv x).const_mul 2).const_sub 1).fun_mul (gap_deriv h x)
  have hg := (vel_deriv L x).fun_mul (bend_deriv h x)
  refine ((vel_deriv L x).fun_mul (hf.fun_sub hg)).congr_deriv ?_
  rw [J3]
  ring

def jumpThird (h : Certificate L) : Third (J L) where
  d := Jprime L
  e := J2 L
  t := J3 L
  first := h.J_deriv
  second := Jprime_deriv h
  third := J2_deriv h

def seamThird (h : Certificate L) : Third (g L) where
  d x := exp (-J L x)
  e x := -Jprime L x * exp (-J L x)
  t x := (Jprime L x^2 - J2 L x)*exp (-J L x)
  first x := by rw [h.exp_neg_J]; exact h.g_deriv x
  second x := by
    refine (h.J_deriv x).neg.exp.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  third x := by
    refine ((Jprime_deriv h x).neg.fun_mul (h.J_deriv x).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring

private theorem gap_bound (h : Certificate L) (x : ℝ) : |gap L x| ≤ 0.7 := by
  have ha := h.a_mem x
  have hb := h.b_mem x
  have ht : |a L x-b L x| ≤ 1.34 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.theta.2]
  exact (h.slope_difference (Set.Ioo_subset_Ioc_self ha) (Set.Ioo_subset_Ioc_self hb)).trans
    (by linarith only [ht])

private theorem bend_bound (h : Certificate L) (x : ℝ) : |bend L x| ≤ 1.04 := by
  obtain ⟨ha,hb⟩ := h.curvature_bound (Set.Ioo_subset_Ioc_self (h.a_mem x))
  obtain ⟨hc,hd⟩ := h.curvature_bound (Set.Ioo_subset_Ioc_self (h.b_mem x))
  rw [bend,abs_of_pos (add_pos ha hc)]
  linarith only [hb,hd]

private theorem logistic (x : ℝ) : p x * (1-p x) ≤ 0.25 := by
  linarith only [sq_nonneg (p x - 0.5)]

private theorem factor (x : ℝ) : |1-2*p x| ≤ 1 ∧ |(1-2*p x)^2-2*p x*(1-p x)| ≤ 1 := by
  have hp := p_pos x
  have hq := q_pos x
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [hp,hq,logistic x,mul_pos hp hq]

private theorem velocity_bound (h : Certificate L) (x : ℝ) : |velocity L x| ≤ 0.34 := by
  rw [abs_of_pos (h.velocity_pos x),velocity,mul_assoc]
  exact (mul_le_mul h.theta.2.le (logistic x) (mul_pos (p_pos x) (q_pos x)).le
    (by norm_num)).trans (by norm_num)

private theorem velocity_weight (h : Certificate L) {x : ℝ} (hx : 0 ≤ x) :
    |velocity L x| ≤ 0.34*weight x := by
  rw [weight,mul_min_of_nonneg _ _ (by norm_num),mul_one]
  refine le_min (velocity_bound h x) ?_
  have he : exp (-x) ≤ exp (-0.60*x) := exp_le_exp.mpr (by linarith only [hx])
  have hp : p x*(1-p x) ≤ exp (-0.60*x) :=
    (mul_le_of_le_one_left (q_pos x).le (sub_pos.mp (q_pos x)).le).trans
      ((q_bound x).le.trans he)
  rw [abs_of_pos (h.velocity_pos x),velocity,mul_assoc]
  exact (mul_le_mul h.theta.2.le hp (mul_pos (p_pos x) (q_pos x)).le
    (by norm_num)).trans (by linarith only [exp_pos (-0.60*x)])

private theorem J2_bound (h : Certificate L) (x : ℝ) : |J2 L x| ≤ 0.36 := by
  have hf := (factor x).1
  have hg := gap_bound h x
  have hv := velocity_bound h x
  have hb := bend_bound h x
  rw [J2,abs_mul]
  refine (mul_le_mul hv (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ (0.34:ℝ)*(1*0.7+0.34*1.04) := by gcongr
    _ ≤ _ := by norm_num

theorem jump_rate (h : Certificate L) {x : ℝ} (hx : 0 ≤ x) :
    ‖(jumpThird h).t x‖ ≤ 0.8*weight x := by
  have ⟨hf,hh⟩ := factor x
  have hg := gap_bound h x
  have hv := velocity_bound h x
  have hb := bend_bound h x
  have hc : |deriv curvature (a L x)-deriv curvature (b L x)| ≤ 4 :=
    (abs_sub _ _).trans ((add_le_add (curvature_rate h (h.a_mem x))
      (curvature_rate h (h.b_mem x))).trans (by norm_num))
  have hw := (weight_pos x).le
  change ‖J3 L x‖ ≤ _
  rw [Real.norm_eq_abs,J3,abs_mul]
  refine (mul_le_mul (velocity_weight h hx) ((abs_sub _ _).trans (add_le_add
    (abs_sub _ _) le_rfl)) (abs_nonneg _) (by positivity)).trans ?_
  simp only [abs_mul,abs_pow]
  calc
    _ ≤ 0.34*weight x*((1*0.7+3*0.34*1*1.04)+0.34^2*4) := by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    _ ≤ _ := by linarith only [hw]

theorem seam_bound (h : Certificate L) (x : ℝ) :
    (seamThird h).Bound x 1 0.091 0.4 := by
  have hg : |exp (-J L x)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),← g_speed h]
    exact (h.derivative_bounds x).2.le
  have hj := (h.Jprime_sup x).le
  constructor
  · exact hg
  · change ‖-Jprime L x * exp (-J L x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_mul hj hg (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · change ‖(Jprime L x^2-J2 L x)*exp (-J L x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul (abs_sub _ _) hg (abs_nonneg _) (by positivity)).trans ?_
    rw [abs_pow,mul_one]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hj 2) (J2_bound h x)).trans (by norm_num)

end

end TetrationEnergy.Single.Fixed.Cert

