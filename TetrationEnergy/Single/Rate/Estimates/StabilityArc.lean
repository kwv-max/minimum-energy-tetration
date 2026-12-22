import TetrationEnergy.Single.Rate.Estimates.CompactFields

/-! Boundary identities for the two fields after subtracting the common profile.
The normalization uses the full angular average before damping. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology MeasureTheory Real Strip
open scoped ComplexConjugate

variable {n : ℕ} {L T d p κ ν : ℝ} {X H S F : ℂ → ℂ}

def scaledField (c : ℝ) (F : ℂ → ℂ) (z : ℂ) := (c : ℂ) * F z

theorem gauge_sq (L T : ℝ) (X S : ℂ → ℂ) (v : Data n) :
    (gauge L T X S n v)^2 =
      (2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π, density L T X S v t := by
  unfold gauge
  apply Real.sq_sqrt
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro t _
  unfold density Arc.weighted Arc.mass
  positivity

private theorem field_regular (hT : T ∈ Ioo 0 π) (hp : 0 < p)
    (hc : CornerControl T p F) (hf : DifferentiableOn ℂ F disk) (c : ℝ) :
    Strip.Regular (scaledField c F ∘ chi T) := by
  obtain ⟨C, _, hC⟩ := chi_decay hT hc hp
  apply Strip.Regular.of_eventual (a := p) (C := ‖(c : ℂ)‖ * C) (R := Real.log 2) _ _ hp
  · intro z hz hfar
    rw [Function.comp_apply, scaledField, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC z hz hfar) (norm_nonneg _)
  · exact (continuousOn_const.mul hc.1).comp
      (fun z hz => (chi_analytic hT hz).continuousAt.continuousWithinAt)
      (fun _ hz => chi_mem_away hT hz)
  · exact ((differentiableOn_const (c : ℂ)).mul hf).comp
      (fun z hz => (chi_analytic hT (open_subset_closed hz)).differentiableAt.differentiableWithinAt)
      (fun _ hz => chi_mem_disk hT hz)

private theorem profile_reflects (hT : T ∈ Ioo 0 π) (hs : Profile L T d X H S) (c : ℝ) :
    Reflects (scaledField c S ∘ chi T) := by
  have he (x y : ℝ) (hy : y ∈ Icc 0 π) :
      trace (scaledField c S ∘ chi T) y (-x) = conj (trace (scaledField c S ∘ chi T) y x) := by
    have hz := ofReal_add_mul_I_mem x hy
    have hx : (↑(-x) : ℂ) + y * Complex.I = -conj ((x : ℂ) + y * Complex.I) := by
      simp
      ring
    simp only [trace, Function.comp_apply, scaledField, hx, chi_reflect hT hz,
      hs.symmetry _ (chi_mem_away hT hz), map_mul, Complex.conj_ofReal]
  exact ⟨fun x => he x 0 (left_mem_Icc.mpr pi_pos.le),
    fun x => he x π (right_mem_Icc.mpr pi_pos.le)⟩

private theorem reflects_sub {G : ℂ → ℂ} (hf : Reflects F) (hg : Reflects G) :
    Reflects (F - G) := by
  have he (x y : ℝ) : trace (F - G) y x = trace F y x - trace G y x := rfl
  exact ⟨fun x => by rw [he, he, hf.bottom, hg.bottom, map_sub],
    fun x => by rw [he, he, hf.top, hg.top, map_sub]⟩

variable (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
include hx hL hs

theorem residual_regular (v : Data n) (c : ℝ) :
    Strip.Regular (scaledField c (first X S v) ∘ chi T) ∧
    Strip.Regular (scaledField c (second L X S v) ∘ chi T) := by
  obtain ⟨hF, hG⟩ := controls hx hL hs v
  obtain ⟨hdF, hdG⟩ := fields_differentiable hx hL hs v
  have hp := sub_pos.mpr hx.exponent
  exact ⟨field_regular hx.angle hp hF hdF c, field_regular hx.angle hp hG hdG c⟩

theorem residual_reflects (hr : ∀ w ∈ disk, X (conj w) = conj (X w)) (v : Data n) (c : ℝ) :
    Reflects (scaledField c (first X S v) ∘ chi T) ∧
    Reflects (scaledField c (second L X S v) ∘ chi T) := by
  obtain ⟨hF, hG⟩ := Strip.scaled_reflects hx hL hr v c
  have hS := profile_reflects hx.angle hs c
  have eq (P Y : ℂ → ℂ) : scaledField c (pull P Y - S) ∘ chi T =
      scaledPull T c P Y - scaledField c S ∘ chi T := by
    funext z
    simp only [Function.comp_apply, scaledField, Pi.sub_apply, scaledPull, mul_sub]
  rw [first, second, eq, eq]
  exact ⟨reflects_sub hF hS, reflects_sub hG hS⟩

theorem unit_size (v : Data n) {c : ℝ} (hc : c * gauge L T X S n v = 1) :
    (∫ x, physicalSize (scaledField c (first X S v) ∘ chi T)
      (scaledField c (second L X S v) ∘ chi T) x) = 2 * (2*π*sin T) := by
  let F := first X S v
  let G := second L X S v
  have hi : IntervalIntegrable (Arc.weighted T (Arc.mass F G)) volume 0 (2*π) :=
    density_integrable hx hL hs v
  have he : Arc.weighted T (Arc.mass F G) = density L T X S v := rfl
  change (∫ x, physicalSize (fun z => (c:ℂ) * (F ∘ chi T) z)
    (fun z => (c:ℂ) * (G ∘ chi T) z) x) = _
  rw [Arc.size_scale, integral_const_mul, Arc.integral_size hx.angle hi, he]
  have hn := congrArg (fun t : ℝ => t^2) hc
  rw [mul_pow, gauge_sq, one_pow] at hn
  field_simp at hn
  linear_combination 2 * sin T * hn

theorem residual_form (v : Data n) (c : ℝ) :
    (∫ x, physicalForm (scaledField c (first X S v) ∘ chi T)
      (scaledField c (second L X S v) ∘ chi T) x) =
      2 * (c^2*sin T) * Arc.angularForm T (first X S v) (second L X S v) := by
  obtain ⟨hF, hG⟩ := residual_regular hx hL hs v 1
  have he (P : ℂ → ℂ) : scaledField 1 P = P := by funext z; simp [scaledField]
  rw [he] at hF hG
  obtain ⟨hl, hr⟩ := Arc.form_integrable hx.angle hF hG
  change (∫ x, physicalForm (fun z => (c:ℂ) * (first X S v ∘ chi T) z)
    (fun z => (c:ℂ) * (second L X S v ∘ chi T) z) x) = _
  rw [Arc.form_scale, integral_const_mul, Arc.integral_form hx.angle hl hr]
  ring

theorem small_form {φ : ℕ → ℕ} (v : ∀ i, Data (φ i)) (c : ℕ → ℝ) {C : ℝ}
    (hn : ∀ i, c i * gauge L T X S (φ i) (v i) = 1)
    (hz : Tendsto (fun i => c i * budget κ ν (v i)) atTop (𝓝 0))
    (hb : ∀ i, |Arc.angularForm T (first X S (v i)) (second L X S (v i))| ≤
      C * gauge L T X S (φ i) (v i) * budget κ ν (v i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ x, physicalForm (scaledField (c i) (first X S (v i)) ∘ chi T)
        (scaledField (c i) (second L X S (v i)) ∘ chi T) x) ≤ ε := by
  intro ε hε
  have h := hz.const_mul (2*sin T*C)
  rw [mul_zero] at h
  have ht := sin_pos_of_mem_Ioo hx.angle
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
  rw [residual_form hx hL hs]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb i))
    (by positivity : 0 ≤ 2 * ((c i)^2 * sin T))).trans ?_
  refine le_trans (le_of_eq ?_) hi.le
  linear_combination (2*sin T*C*(c i*budget κ ν (v i))) * hn i

end TetrationEnergy.Single.Rate
