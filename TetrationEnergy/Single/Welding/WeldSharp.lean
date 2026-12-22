import TetrationEnergy.Single.Fixed.FixedPoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A cubic lower bound for sine suffices to sharpen the uniform
estimate of |J'| on both bases. No infinite product is used. -/
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Set Real

structure Envelope (L R c : ℝ) : Prop where
  pos : 0 < c
  size : θ L^2 ≤ R
  upper : R ≤ 2
  dec : 1/108-c/3+c*(R+R)/36 ≤ 0
  last : 0 ≤ c-1/12+R*(1/108-c/3)+c*R^2/36

variable {L R c x y : ℝ}

theorem Envelope.poly (hc : Envelope L R c) (h : y ≤ R) :
    1 ≤ (1-y/6)^2 * (1+y/3+c*y^2) := by
  have hs : 1/108-c/3+c*(y+R)/36 ≤ 0 := by
    linarith only [hc.dec,mul_le_mul_of_nonneg_left h hc.pos.le]
  have hh : 0 ≤ c-1/12+y*(1/108-c/3)+c*y^2/36 := by
    linarith only [hc.last,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hs]
  linarith only [mul_nonneg (sq_nonneg y) hh]

theorem Envelope.curve (hc : Envelope L R c) (h : Certificate L) (hx : x ∈ Ioc 0 (θ L)) :
    curvature x ≤ 1/3+c*x^2 := by
  have hp := hx.1
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [hx.2,h.theta_mem.2,pi_pos])
  have he : x^2 ≤ R := (pow_le_pow_left₀ hp.le hx.2 2).trans hc.size
  have hm : 1 ≤ (1-x^2/6)^2 * (1+x^2/3+c*(x^2)^2) := hc.poly he
  have hn : 0 ≤ x*(1-x^2/6) := mul_nonneg hp.le (by linarith only [he,hc.upper])
  have ht : x*(1-x^2/6) ≤ sin x := by linarith only [sin_ge_sub_cube hp.le]
  have hc' := hc.pos
  have hk := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ht 2)
    (show 0 ≤ 1+x^2/3+c*(x^2)^2 by positivity)
  unfold curvature
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg x),hk]

theorem Envelope.monotone (hc : Envelope L R c) (h : Certificate L) :
    MonotoneOn (fun z => slopeF z + z/3 + c*z^3/3) (Ioc 0 (θ L)) := by
  have hd (z : ℝ) (hz : z ∈ Ioc 0 (θ L)) :
      HasDerivAt (fun t => slopeF t + t/3 + c*t^3/3) (-curvature z + 1/3 + c*z^2) z := by
    have h' := slopeF_deriv (x := z) ⟨hz.1,hz.2.trans_lt h.theta_mem.2⟩
    convert! (h'.add ((hasDerivAt_id' z).div_const 3)).add
      ((((hasDerivAt_id' z).pow 3).const_mul c).div_const 3) using 1
    norm_num
    ring
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz => by linarith only [hc.curve h (interior_subset hz)])

theorem Envelope.slope_bound (hc : Envelope L R c) (h : Certificate L)
    (hx : x ∈ Ioc 0 (θ L)) (hy : y ∈ Ioc 0 (θ L)) (hs : x+y=θ L) :
    |slopeF x - slopeF y| ≤ ((1+c*R)/3) * |x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this hy hx ((add_comm _ _).trans hs) (not_le.mp hxy).le
  have ha := slopeF_decreasing.antitoneOn
    (show x ∈ Ioo 0 (π/2) from ⟨hx.1,hx.2.trans_lt h.theta_mem.2⟩)
    (show y ∈ Ioo 0 (π/2) from ⟨hy.1,hy.2.trans_lt h.theta_mem.2⟩) hxy
  rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonpos (sub_nonpos.mpr hxy)]
  have ht : y^2+x*y+x^2 ≤ R := by
    have hm := hc.size
    rw [← hs] at hm
    linarith only [hm,mul_pos hx.1 hy.1]
  have he := mul_le_mul_of_nonneg_left ht (mul_nonneg hc.pos.le (sub_nonneg.mpr hxy))
  linarith only [hc.monotone h hx hy hxy,he]

theorem Envelope.uniform (hc : Envelope L R c) (h : Certificate L) (x : ℝ) :
    |Jprime L x| ≤ R * (1+c*R)/3 * (1/(6*1.732)) := by
  have ht := hc.slope_bound h (Ioo_subset_Ioc_self (h.a_mem x))
    (Ioo_subset_Ioc_self (h.b_mem x)) (a_add_b L x)
  have hab : a L x - b L x = θ L * (2*p x - 1) := by unfold a b; ring
  rw [hab, abs_mul, abs_of_pos h.theta_mem.1] at ht
  rw [Jprime, abs_mul, abs_of_pos (h.velocity_pos x)]
  have hr : 0 ≤ R := (sq_nonneg _).trans hc.size
  have hp := hc.pos
  have hs : 1.732 ≤ √3 := by
    apply (le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (h.velocity_pos x).le
    _ = θ L^2 * (1+c*R)/3 * (p x*(1-p x)*|2*p x-1|) := by unfold velocity; ring
    _ ≤ R * (1+c*R)/3 * (1/(6*√3)) :=
      mul_le_mul (by gcongr; exact hc.size) (logistic_factor (p x))
        (mul_nonneg (mul_nonneg (p_pos _).le (q_pos _).le) (abs_nonneg _)) (by positivity)
    _ ≤ _ := by gcongr

theorem two_envelope : Envelope (log 2) 1.182 0.113 := by
  refine ⟨by norm_num,?_,by norm_num,by norm_num,by norm_num⟩
  exact (pow_le_pow_left₀ two.theta_mem.1.le two_bracket.theta.hi 2).trans (by norm_num)

theorem e_envelope : Envelope 1 1.791 0.136 := by
  refine ⟨by norm_num,?_,by norm_num,by norm_num,by norm_num⟩
  exact (pow_le_pow_left₀ e.theta_mem.1.le e_bracket.theta.hi 2).trans (by norm_num)

theorem Jprime_two_sharp (x : ℝ) : |Jprime (log 2) x| < 0.043 :=
  (two_envelope.uniform two x).trans_lt (by norm_num)

theorem Jprime_e_sharp (x : ℝ) : |Jprime 1 x| < 0.07145 :=
  (e_envelope.uniform e x).trans_lt (by norm_num)

end TetrationEnergy.Single.Fixed
