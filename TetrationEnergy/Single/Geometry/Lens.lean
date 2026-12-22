import TetrationEnergy.Single.Orbit.OrbitFundamental

/-!
# The closed and half-open physical lenses

The upper edge of the logarithmic strip runs along the circular arc.
Its removal makes exactly the radial inequality strict. The lower,
vertical chord remains in the half-open lens.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp
open scoped Real ComplexConjugate
variable {L x : ℝ} {z w : ℂ}

def lens (L : ℝ) := J₀ L '' core L
def lensHalf (L : ℝ) := J₀ L '' half L

theorem lens_eq (h : Certificate L) :
    lens L = {z : ℂ | m L ≤ z.re ∧ ‖z‖ ≤ ‖P L‖ ∧ z ≠ P L ∧ z ≠ conj (P L)} :=
  (fundamental_bijective h).image_eq

theorem lens_eq_fundamental (h : Certificate L) : lens L = fundamental L :=
  (fundamental_bijective h).image_eq

theorem lens_bottom (h : Certificate L) :
    J₀ L '' range Complex.ofReal = {z : ℂ | z.re = m L ∧ |z.im| < Y L} := by
  rw [← range_comp]
  exact h.vertical_segment

private theorem strict_cross (h : Certificate L) (hw : w ≠ conj (P L))
    (he : exp z = (P L - w)/(w - conj (P L))) :
    ‖w‖ < ‖P L‖ ↔ (exp z * conj (P L)).im < 0 := by
  have hd := normSq_pos.mpr (sub_ne_zero.mpr hw)
  have ha : (exp z * conj (P L)).im * normSq (w - conj (P L)) =
      Y L * (normSq w - normSq (P L)) := by
    rw [he,mul_im,div_re,div_im]
    field_simp
    simp only [sub_im,sub_re,conj_im,conj_re,normSq_apply,P]
    ring
  have hy : 0 < Y L := zero_lt_one.trans h.Y_range.1
  symm
  rw [← mul_lt_mul_iff_left₀ hd,zero_mul,ha,← mul_zero (Y L),mul_lt_mul_iff_right₀ hy,
    sub_lt_zero,normSq_eq_norm_sq,normSq_eq_norm_sq,sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Within the closed strip the radius is maximal exactly at height θ. -/
theorem core_norm_lt_iff (h : Certificate L) (hz : z ∈ core L) :
    ‖J₀ L z‖ < ‖P L‖ ↔ z ∈ half L := by
  have hn := (zone_chart (core_zone h hz)).ne
  rw [strict_cross h (Maps.J_ne_ends h hn).2 (h.cross_ratio hn).symm,
    ← h.root.fixed,← exp_conj,← exp_add,exp_im,add_im,conj_im,mul_im,
    ofReal_re,ofReal_im,zero_mul,add_zero,← sub_eq_add_neg,
    show (P L).im = Y L from rfl,h.root.theta_eq]
  constructor
  · intro hs
    refine ⟨hz.1, lt_of_le_of_ne hz.2 ?_⟩
    intro he
    simp [he] at hs
  exact fun hu => mul_neg_of_pos_of_neg (Real.exp_pos _)
    (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hu.2)
      (by linarith only [hz.1,h.root.angle.2]))

theorem lensHalf_eq (h : Certificate L) :
    lensHalf L = {z : ℂ | m L ≤ z.re ∧ ‖z‖ < ‖P L‖} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hm := half_core L hz
    exact ⟨((fundamental_bijective h).mapsTo hm).1,(core_norm_lt_iff h hm).mpr hz⟩
  rintro ⟨hr,hn⟩
  have hw : w ∈ fundamental L :=
    ⟨hr,hn.le,fun he => hn.ne (congrArg norm he),
      fun he => hn.ne ((congrArg norm he).trans (norm_conj _))⟩
  obtain ⟨u,hu,rfl⟩ := (fundamental_bijective h).surjOn hw
  exact ⟨u,(core_norm_lt_iff h hu).mp hn,rfl⟩

theorem lensHalf_subset (L : ℝ) : lensHalf L ⊆ lens L :=
  image_mono (half_core _)

theorem lensHalf_bijective (h : Certificate L) :
    BijOn (J₀ L) (half L) (lensHalf L) :=
  ((fundamental_bijective h).injOn.mono (half_core _)).bijOn_image

theorem lens_real (h : Certificate L) :
    (x:ℂ) ∈ lens L ↔ x ∈ Icc (m L) ‖P L‖ := by
  rw [lens_eq_fundamental h,fundamental_real h]

theorem lensHalf_real (h : Certificate L) :
    (x:ℂ) ∈ lensHalf L ↔ x ∈ Ico (m L) ‖P L‖ := by
  rw [lensHalf_eq h,mem_setOf,ofReal_re,norm_real,Real.norm_eq_abs,mem_Ico]
  exact and_congr_right fun hx => by rw [abs_of_nonneg (h.m_range.1.le.trans hx)]

theorem real_mem_lensHalf (h : Certificate L) (hx : x ∈ Icc (m L) 1) :
    (x:ℂ) ∈ lensHalf L := (lensHalf_real h).mpr ⟨hx.1,hx.2.trans_lt (radius_gt h)⟩

theorem exp_mem_lens (h : Certificate L) (hx : x ∈ Icc 0 (m L)) :
    exp ((L:ℂ)*(x:ℂ)) ∈ lens L := by
  rw [← ofReal_mul,← ofReal_exp,lens_real h,radius h]
  exact ⟨h.m_range.2.le.trans (Real.one_le_exp (mul_nonneg h.root.Lpos.le hx.1)),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 h.root.Lpos.le)⟩

end TetrationEnergy.Single.Orbit
