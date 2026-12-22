import TetrationEnergy.Single.Orbit.OrbitCollar

/-! The physical fundamental domain. The two sector inequalities of the
cross ratio give a vertical chord and a circular arc. Both endpoints are
omitted, exactly as for the closed strip of finite abscissae. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp
open scoped Real ComplexConjugate

variable {L t : ℝ} {z x : ℂ}

def fundamental (L : ℝ) := {x : ℂ |
  m L ≤ x.re ∧ ‖x‖ ≤ ‖P L‖ ∧ x ≠ P L ∧ x ≠ conj (P L)}

theorem radius (h : Certificate L) : ‖P L‖ = Real.exp (L * m L) := by
  conv_lhs => rw [← h.root.fixed,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  rfl

theorem radius_gt (h : Certificate L) : 1 < ‖P L‖ := by
  rw [radius h,Real.one_lt_exp_iff]
  exact mul_pos h.root.Lpos h.m_range.1

theorem fundamental_real (h : Certificate L) :
    (t:ℂ) ∈ fundamental L ↔ t ∈ Icc (m L) ‖P L‖ := by
  constructor
  · rintro ⟨hr,hn,_⟩
    rw [norm_real,Real.norm_eq_abs] at hn
    exact ⟨hr,(le_abs_self _).trans hn⟩
  · intro ht
    refine ⟨ht.1,?_,?_,?_⟩
    · rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (h.m_range.1.le.trans ht.1)]
      exact ht.2
    · intro he
      have hi := congrArg Complex.im he
      simp [P] at hi
      linarith only [hi,h.Y_range.1]
    · intro he
      have hi := congrArg Complex.im he
      simp [P] at hi
      linarith only [hi,h.Y_range.1]

private theorem nonpos_left {a b : ℝ} (ha : 0 < a) : a*b ≤ 0 ↔ b ≤ 0 := by
  constructor
  · intro hb
    exact (mul_le_mul_iff_right₀ ha).mp (by rwa [mul_zero])
  · exact fun hb => mul_nonpos_of_nonneg_of_nonpos ha.le hb

private theorem nonpos_right {a b : ℝ} (hb : 0 < b) : a*b ≤ 0 ↔ a ≤ 0 := by
  rw [mul_comm,nonpos_left hb]

theorem sector (h : Certificate L) (hz : z.im ∈ Ioc (-π) π) :
    z ∈ core L ↔ 0 ≤ (exp z).im ∧ (exp z * conj (P L)).im ≤ 0 := by
  rw [← h.root.fixed,← exp_conj,← exp_add,exp_im,exp_im,add_im,conj_im,mul_im,
    ofReal_re,ofReal_im,zero_mul,add_zero,← sub_eq_add_neg,
    show (P L).im = Y L from rfl,h.root.theta_eq]
  rw [mul_nonneg_iff_of_pos_left (Real.exp_pos _),nonpos_left (Real.exp_pos _)]
  constructor
  · intro hu
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hz.2,?_⟩
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.2)
      (by linarith only [hu.1,h.root.angle.2])
    rw [← neg_sub z.im,Real.sin_neg] at hs
    exact neg_nonneg.mp hs
  · rintro ⟨h₁,h₂⟩
    constructor
    · by_contra! he
      have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr he) (by linarith only [hz.1])
      rw [Real.sin_neg] at hs
      linarith only [h₁,hs]
    · by_contra! he
      exact h₂.not_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr he)
        (by linarith only [hz.2,h.root.angle.1]))

theorem cross_sector (h : Certificate L) (hx : x ≠ conj (P L))
    (he : exp z = (P L - x)/(x - conj (P L))) :
    (0 ≤ (exp z).im ∧ (exp z * conj (P L)).im ≤ 0) ↔
      m L ≤ x.re ∧ ‖x‖ ≤ ‖P L‖ := by
  have hd := normSq_pos.mpr (sub_ne_zero.mpr hx)
  have h₁ : (exp z).im * normSq (x - conj (P L)) = 2*Y L*(x.re - m L) := by
    rw [he,div_im,← sub_div,div_mul_cancel₀ _ hd.ne']
    simp only [sub_im,sub_re,conj_im,conj_re,P]
    ring
  have h₂ : (exp z * conj (P L)).im * normSq (x - conj (P L)) =
      Y L * (normSq x - normSq (P L)) := by
    rw [he,mul_im,div_re,div_im]
    field_simp
    simp only [sub_im,sub_re,conj_im,conj_re,normSq_apply,P]
    ring
  have hp : 0 < Y L := zero_lt_one.trans h.Y_range.1
  rw [← mul_nonneg_iff_of_pos_right hd,h₁,mul_nonneg_iff_of_pos_left (mul_pos two_pos hp),
    sub_nonneg,← nonpos_right hd,h₂,nonpos_left hp,sub_nonpos,
    normSq_eq_norm_sq,normSq_eq_norm_sq,sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem collar_angle (h : Certificate L) (hz : z ∈ collar L) : z.im ∈ Ioc (-π) π :=
  ⟨by linarith only [Real.pi_gt_three,hz.1],by linarith only [Real.pi_gt_three,hz.2,h.theta.2]⟩

theorem collar_inj (h : Certificate L) : InjOn (J₀ L) (collar L) := by
  intro u hu v hv he
  have hh := (Maps.J_eq_iff h (zone_chart (collar_zone h hu)).ne
    (zone_chart (collar_zone h hv)).ne).mp he
  have hg := congrArg Complex.log hh
  rwa [log_exp (collar_angle h hu).1 (collar_angle h hu).2,
    log_exp (collar_angle h hv).1 (collar_angle h hv).2] at hg

theorem fundamental_bijective (h : Certificate L) :
    BijOn (J₀ L) (core L) (fundamental L) := by
  refine ⟨?_,(collar_inj h).mono (core_collar L),?_⟩
  · intro u hu
    have hn := (zone_chart (core_zone h hu)).ne
    have hh := Maps.J_ne_ends h hn
    have hs := (sector h (collar_angle h (core_collar L hu))).mp hu
    have ht := (cross_sector h hh.2 (h.cross_ratio hn).symm).mp hs
    exact ⟨ht.1,ht.2,hh⟩
  · rintro x ⟨hr,hm,hp,hq⟩
    let q := (P L - x)/(x - conj (P L))
    have hn : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp.symm) (sub_ne_zero.mpr hq)
    refine ⟨log q,?_,(Maps.J_inverse h hq (exp_log hn)).2⟩
    have ha : (log q).im ∈ Ioc (-π) π := by rw [log_im]; exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩
    rw [sector h ha,
      cross_sector h hq (exp_log hn)]
    exact ⟨hr,hm⟩

/-- If both points of an exponential step lie in the fundamental
domain, the step starts on the vertical chord. -/
theorem fundamental_step (h : Certificate L) (hx : x ∈ fundamental L)
    (hy : exp ((L:ℂ)*x) ∈ fundamental L) : ∃ t : ℝ, J₀ L t = x := by
  have hh := hy.2.1
  rw [norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,radius h,Real.exp_le_exp,
    mul_le_mul_iff_right₀ h.root.Lpos] at hh
  have he := hx.1.antisymm hh
  change x ∈ Set.range (fun t : ℝ => J₀ L t)
  rw [h.vertical_segment]
  refine ⟨he.symm,?_⟩
  have hn := pow_le_pow_left₀ (norm_nonneg _) hx.2.1 2
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply] at hn
  change x.re*x.re + x.im*x.im ≤ m L*m L + Y L*Y L at hn
  rw [he] at hn
  have hle : |x.im| ≤ Y L := by
    apply le_of_sq_le_sq _ (zero_le_one.trans h.Y_range.1.le)
    rw [sq_abs]
    nlinarith only [hn]
  apply lt_of_le_of_ne hle
  intro hi
  rcases le_total 0 x.im with hp|hp
  · rw [abs_of_nonneg hp] at hi
    exact hx.2.2.1 (Complex.ext he.symm hi)
  · rw [abs_of_nonpos hp] at hi
    exact hx.2.2.2 (Complex.ext he.symm (by rw [conj_im]; exact neg_eq_iff_eq_neg.mp hi))

end TetrationEnergy.Single.Orbit
