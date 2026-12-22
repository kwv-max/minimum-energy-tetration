import TetrationEnergy.Single.Orbit.OrbitBack

/-! Converting the final descent height into a choice of chart.  The
vertical overlap at infinity is wider than 0.06. This allows a margin of
0.03 to both edges in one of the two charts. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology
open scoped Real ComplexConjugate

variable {L T r a b : ℝ} {σ : ℂ → ℂ} {z v : ℂ}

def Safe (σ : ℂ → ℂ) (a b : ℝ) (z : ℂ) : Prop :=
  profile σ z.re a + 0.03 ≤ z.im ∧ z.im + 0.03 ≤ profile σ z.re b

theorem Safe.mem (hz : Safe σ a b z) :
    z ∈ band (fun t => profile σ t a) (fun t => profile σ t b) :=
  ⟨by linarith only [hz.1],by linarith only [hz.2]⟩

theorem derivative_control {d : ℂ} (hp : 0 < d.re)
    (hb : (d⁻¹).re ∈ Icc 1.07 1.48) (hi : Inclined d) :
    ‖d‖ ≤ 1 ∧ 1 ≤ 1.51*d.re := by
  constructor
  · have h : 1 ≤ ‖d‖⁻¹ := by
      rw [← norm_inv]
      linarith only [hb.1,re_le_norm (d⁻¹)]
    simpa only [inv_inv] using inv_le_one_of_one_le₀ h
  have hu := hb.2
  rw [inv_re,div_le_iff₀ (normSq_pos.mpr (Warp.ne_of_re hp)),normSq_apply] at hu
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hu,hs,sq_nonneg d.re]

namespace Shape
variable (s : Shape L T σ)
include s

theorem far_control (hv : v ∈ flat (T-π) (T+2*π)) (hr : 5.5 < |(σ v).re|) :
    ‖deriv σ v‖ ≤ 1 ∧ 1 ≤ 1.51*(deriv σ v).re := by
  have hm := flat_subset _ _ hv
  have hb := s.far _ hr v.im hv
  rw [s.horizontal.source_recover hm] at hb
  exact derivative_control (s.positive _ hm) hb.1 hb.2

theorem far_gap (hr : 5.5 < |r|) (ha : a ∈ Icc (T-π) (T+2*π))
    (hb : b ∈ Icc (T-π) (T+2*π)) (hab : a ≤ b) :
    b-a ≤ (profile σ r b - profile σ r a)*1.48 ∧
      (profile σ r b - profile σ r a)*1.07 ≤ b-a := by
  have hh := s.horizontal.profile_gap (B := 1.48) r (by norm_num : (0:ℝ) < 1.07)
    (fun y hy => (s.far r hr y hy).1) ha hb hab
  exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ) < 1.48)).mp hh.1,
    (le_div_iff₀ (by norm_num : (0:ℝ) < 1.07)).mp hh.2⟩

theorem choose_strip (hz : Hit σ T z) :
    Safe σ (T+π) (T+2*π) (z + period) ∨ Safe σ (T-π) T z := by
  obtain ⟨hr,hl,hu⟩ := hz
  unfold excess at hl hu
  have h₀' := Ioo_subset_Icc_self (h₀ T)
  have h₁' := Ioo_subset_Icc_self (h₁ T)
  have hwidth := (s.far_gap hr h₀' h₁' (by linarith [Real.pi_pos])).2
  have hover := (s.far_gap hr (hneg T) (h₂ T) (h₂ T).1).1
  rcases le_or_gt (z.im + 2*π + 0.03) (profile σ z.re (T+2*π)) with hh|hh
  · left
    simp [Safe,period]
    exact ⟨by linarith only [hl,hwidth,Real.pi_gt_three],hh⟩
  · exact Or.inr ⟨by linarith only [hover,hh,Real.pi_gt_three],by linarith only [hu]⟩

theorem angular_margin (hr : 5.5 < |(σ v).re|) (ha : a ∈ Icc (T-π) (T+2*π))
    (hb : b ∈ Icc (T-π) (T+2*π)) (hv : v ∈ flat a b) (hm : Safe σ a b (σ v)) :
    v.im - a ∈ Icc 0.03 (b-a-0.03) := by
  have hc : v.im ∈ Icc (T-π) (T+2*π) := ⟨ha.1.trans hv.1.le,hv.2.le.trans hb.2⟩
  have hu := (s.far_gap hr ha hc hv.1.le).2
  have hl := (s.far_gap hr hc hb hv.2.le).2
  rw [s.horizontal.profile_recover hc] at hu hl
  exact ⟨by linarith only [hu,hm.1],by linarith only [hl,hm.2]⟩

theorem row_growth_right (hv : v ∈ flat (T-π) (T+2*π)) (hr : 5.5 < (σ v).re) :
    v.re ≤ 1.51*(σ v).re + |abscissa σ 5.5 v.im| := by
  let a := abscissa σ 5.5 v.im
  have hm := s.horizontal.row_mono (y := v.im) (Ioo_subset_Icc_self hv)
  have ha : horizontal σ v.im a = 5.5 := s.horizontal.abscissa_spec _ (Ioo_subset_Icc_self hv)
  have he : horizontal σ v.im v.re = (σ v).re := by rw [horizontal,point_parts]
  have ht : a < v.re := hm.lt_iff_lt.mp (by rwa [ha,he])
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope (horizontal σ v.im)
    (fun t => (deriv σ (point t v.im)).re) ht
    (fun t _ => (s.horizontal.row_deriv hv t).hasDerivAt.continuousAt.continuousWithinAt)
    (fun t _ => (s.horizontal.row_deriv hv t).hasDerivAt)
  have hh : 5.5 < (σ (point x v.im)).re := ha ▸ hm hx.1
  have hb := (s.far_control (point_flat.mpr hv) (hh.trans_le (le_abs_self _))).2
  rw [hd,he,ha,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr ht)] at hb
  change v.re ≤ 1.51 * (σ v).re + |a|
  linarith only [hb,le_abs_self a]

/-- The anchor abscissa on the compact vertical interval is uniformly
bounded. Its numerical size will only change the final constant. -/
theorem row_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ flat (T-π) (T+2*π), 5.5 < |(σ v).re| →
      |v.re| ≤ 1.51*|(σ v).re| + C := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (s.horizontal.abscissa_continuous 5.5).abs
  let C := max 0 B
  have hh (w : ℂ) (hw : w ∈ flat (T-π) (T+2*π)) (hr : 5.5 < (σ w).re) :
      w.re ≤ 1.51*(σ w).re + C := by
    have hm : |abscissa σ 5.5 w.im| ≤ B := hB (mem_image_of_mem _ (Ioo_subset_Icc_self hw))
    exact (s.row_growth_right hw hr).trans (add_le_add_right (hm.trans (le_max_right _ _)) _)
  refine ⟨C,le_max_left _ _,fun v hv hr => ?_⟩
  have hp : 0 < (σ v).re → 0 ≤ v.re := by
    intro h
    have hm := s.horizontal.row_mono (y := v.im) (Ioo_subset_Icc_self hv)
    apply hm.le_iff_le.mp
    rw [horizontal,horizontal,s.axis_re (Ioo_subset_Icc_self hv),point_parts]
    exact h.le
  have hw : -conj v ∈ flat (T-π) (T+2*π) := by simpa [flat] using hv
  have he := s.reflect v (flat_subset _ _ hv)
  rcases le_total 0 (σ v).re with h|h
  · rw [abs_of_nonneg h] at hr ⊢
    rw [abs_of_nonneg (hp (by linarith only [hr]))]
    exact hh v hv hr
  · rw [abs_of_nonpos h] at hr ⊢
    have hl : v.re ≤ 0 := by
      have hm := s.horizontal.row_mono (y := v.im) (Ioo_subset_Icc_self hv)
      apply hm.le_iff_le.mp
      rw [horizontal,horizontal,s.axis_re (Ioo_subset_Icc_self hv),point_parts]
      exact h
    rw [abs_of_nonpos hl]
    simpa only [he,neg_re,conj_re] using hh _ hw (by simpa only [he,neg_re,conj_re] using hr)

end Shape
end TetrationEnergy.Single.Orbit
