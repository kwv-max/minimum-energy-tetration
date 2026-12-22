import TetrationEnergy.Single.Warp.WarpRange

/-! From the bounds on H to a quantitative inverse and to comparison of
real and imaginary coordinates, including the edges of the basic strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Set Real
open scoped ComplexConjugate NNReal

variable {σ H : ℂ → ℂ} {b t : ℝ → ℝ} {a l h A B M d : ℝ} {z w : ℂ}

/-- No boundary derivative is used. -/
theorem vertical_exp (hb : Continuous b) (ht : Continuous t) (ho : ∀ x, b x < t x)
    (hc : ContinuousOn σ (closedBand b t))
    (hd : ∀ z ∈ band b t, HasDerivAt σ (Complex.exp (-H z)) z)
    (ha : A ∈ Ico 0 (π/2))
    (hm : ∀ z ∈ band b t, (H z).re ∈ Icc 0 B ∧ |(H z).im| ≤ A) :
    Vertical b t (Real.exp (-B) * Real.cos A) σ ∧ ∀ z ∈ band b t, ‖deriv σ z‖ ≤ 1 := by
  have hp : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩
  refine ⟨⟨hb,ht,ho,hc,fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
    mul_pos (Real.exp_pos _) hp,?_⟩,?_⟩
  · intro z hz
    rw [(hd z hz).deriv,Complex.exp_re,Complex.neg_re,Complex.neg_im,Real.cos_neg]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [ha.2,Real.pi_pos] : A ≤ π) (hm z hz).2
    rw [Real.cos_abs] at hcos
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hm z hz).1.2)) hcos
      hp.le (Real.exp_pos _).le
  · intro z hz
    rw [(hd z hz).deriv,Complex.norm_exp,Complex.neg_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hm z hz).1.1

theorem exp_deriv_reflect
    (hb : ∀ x, b (-x) = b x) (ht : ∀ x, t (-x) = t x)
    (hd : ∀ z ∈ band b t, HasDerivAt σ (Complex.exp (-H z)) z)
    (hs : ∀ z ∈ band b t, H (-conj z) = conj (H z))
    (z : ℂ) (hz : z ∈ band b t) : deriv σ (-conj z) = conj (deriv σ z) := by
  have hm : -conj z ∈ band b t := by
    simpa only [band,mem_setOf_eq,Complex.neg_re,Complex.neg_im,
      Complex.conj_re,Complex.conj_im,neg_neg,hb,ht] using hz
  rw [(hd _ hm).deriv,(hd z hz).deriv,hs z hz,← map_neg,Complex.exp_conj]

theorem lipschitz_flat (ho : l < h) (hc : ContinuousOn σ (closedFlat l h))
    (hd : DifferentiableOn ℂ σ (flat l h))
    (hp : 0 ≤ M) (hm : ∀ z ∈ flat l h, ‖deriv σ z‖ ≤ M) :
    LipschitzOnWith (⟨M,hp⟩ : ℝ≥0) σ (closedFlat l h) := by
  have h₀ : LipschitzOnWith (⟨M,hp⟩ : ℝ≥0) σ (flat l h) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (flat_convex l h).norm_image_sub_le_of_norm_deriv_le
      (fun _ h => hd.differentiableAt ((flat_open _ _).mem_nhds h)) hm hy hx
  exact (h₀.closure (hc.mono (closure_minimal (flat_subset l h) (flat_closed l h)))).mono
    (closedFlat_subset_closure ho)

namespace Vertical
variable (v : Vertical b t a σ) (hf : FlatBoundary σ b t l h)
include v hf

theorem chi_exp (hd : ∀ z ∈ band b t, HasDerivAt σ (Complex.exp (-H z)) z)
    (hw : w ∈ flat l h) :
    deriv (chi σ b t) w = Complex.exp (H (chi σ b t w)) := by
  rw [(v.chi_deriv hf.covers hw).hasDerivAt.deriv,
    (hd _ (v.chi_spec hf.covers hw).1).deriv,Complex.exp_neg,inv_inv]

theorem inverse_vertical (hd : 0 < d) (hl : ∀ w ∈ flat l h, d ≤ (deriv (chi σ b t) w).re) :
    Vertical (fun _ => l) (fun _ => h) d (chi σ b t) :=
  ⟨continuous_const,continuous_const,fun _ => v.target_order hf,v.chi_continuous hf,
    (v.chi_analytic hf.covers).differentiableOn,hd,hl⟩

theorem compare_re (hd : 0 < d) (hl : ∀ w ∈ flat l h, d ≤ (deriv (chi σ b t) w).re)
    (hm : ∀ w ∈ flat l h, ‖deriv (chi σ b t) w‖ ≤ M)
    (hs : ∀ s ∈ Icc l h, (chi σ b t (point 0 s)).re = 0)
    (hz : z ∈ closedBand b t) :
    d * |(σ z).re| ≤ |z.re| ∧ |z.re| ≤ M * |(σ z).re| := by
  have hi := v.inverse_vertical hf hd hl
  have hw := v.maps_closed hf hz
  have hx : horizontal (chi σ b t) (σ z).im (σ z).re = z.re := by
    rw [horizontal,point_parts,v.chi_closed_left hf hz]
  have h₀ : horizontal (chi σ b t) (σ z).im 0 = 0 := hs _ hw
  constructor
  · rcases le_total 0 (σ z).re with hp | hn
    · have he := hi.row_gap hw hp
      rw [hx,h₀] at he
      rw [abs_of_nonneg hp]
      linarith [le_abs_self z.re]
    · have he := hi.row_gap hw hn
      rw [hx,h₀] at he
      rw [abs_of_nonpos hn]
      linarith [neg_le_abs z.re]
  · have hM : 0 ≤ M := by
      have hw' : point 0 ((l+h)/2) ∈ flat l h := point_flat.mpr (by
        constructor <;> linarith [v.target_order hf])
      exact (norm_nonneg _).trans (hm _ hw')
    have hL := lipschitz_flat (v.target_order hf) hi.continuous hi.diff hM hm
    have hb := lipschitzOnWith_iff_dist_le_mul.mp hL _ hw _ (point_closedFlat.mpr
      (show (σ z).im ∈ Icc l h from hw) : point 0 (σ z).im ∈ closedFlat l h)
    have he : σ z - point 0 (σ z).im = ((σ z).re:ℂ) := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm,dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs,
      v.chi_closed_left hf hz] at hb
    have hr := Complex.abs_re_le_norm (z - chi σ b t (point 0 (σ z).im))
    rw [Complex.sub_re,hs _ hw,sub_zero] at hr
    exact hr.trans hb

theorem deriv_re_upper (hd : 0 < d) (hl : ∀ w ∈ flat l h, d ≤ (deriv (chi σ b t) w).re)
    (hz : z ∈ band b t) : (deriv σ z).re ≤ d⁻¹ := by
  have hw := v.maps_open hf hz
  have he := hl _ hw
  rw [(v.chi_deriv hf.covers hw).hasDerivAt.deriv,
    v.chi_closed_left hf (band_subset b t hz)] at he
  have hp := speed_lower (v.deriv_pos hz)
  rw [speed_inv] at hp
  exact hp.trans (inv_anti₀ hd he)

theorem vertical_gap_upper (hd : 0 < d) (hl : ∀ w ∈ flat l h, d ≤ (deriv (chi σ b t) w).re)
    {x y u : ℝ} (hy : y ∈ Icc (b x) (t x)) (hu : u ∈ Icc (b x) (t x)) (hyu : y ≤ u) :
    vertical σ x u - vertical σ x y ≤ (u-y)/d := by
  rw [div_eq_inv_mul]
  refine (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
    (v.vertical_continuous x) ?_ ?_ _ hy _ hu hyu
  · rw [interior_Icc]
    exact fun _ hg => (v.vertical_deriv hg).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(v.vertical_deriv hr).deriv]
    exact v.deriv_re_upper hf hd hl (point_band.mpr hr)

end Vertical
end TetrationEnergy.Single.Warp
