import TetrationEnergy.Single.Seams.SignWeldCentral

/-! Explicit middle-edge enclosures for the two normalized extensions. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Fixed Warp
variable {L c T A C s S r : ℝ} {u : Cb} {σ : ℂ → ℂ}

structure CentralProfiles (L T A C s S : ℝ) (σ : ℂ → ℂ) : Prop where
  decreasing : ∀ y ∈ Icc T (T+π), StrictAntiOn (fun t => profile σ t y) (Icc (0:ℝ) 6)
  midpoint : ∀ t, |t| ≤ 6 → profile σ t (T+π) - 2*π ∈ Ioo (s-A*|t|) S
  zero : ∀ t, |t| ≤ 6 → profile σ t T ∈ Ioo (θ L) (θ L + C)
  slant : ∀ t, |t| ≤ 6 → ∀ y ∈ Icc T (T+π),
    |(deriv σ (source σ t y)).im| ≤ A*(deriv σ (source σ t y)).re

theorem central_profiles (d : Band.Data L u c (spanT L u c) A)
    (g : Maps.Extension L (spanT L u c) σ)
    (hi : Maps.Compatible L (spanT L u c) (χ L u c) σ)
    (hm : midS L u c-2*π ∈ Ioo s S) (hv : spanT L u c - tau u c 0 < C*1.14) :
    CentralProfiles L (spanT L u c) A C s S σ := by
  refine ⟨fun _ hy => d.middle_anti g hi hy,?_,?_,fun _ ht _ hy => d.middle_slant g hi ht hy⟩
  · intro t ht
    have hy := right_mem_Icc.mpr (le_add_of_nonneg_right pi_pos.le :
      spanT L u c ≤ spanT L u c + π)
    have hh := d.compatible_profile g hi ht hy
    rw [midS,add_comm π] at hm
    constructor <;> linarith only [hh.1,hh.2,hm.1,hm.2]
  · intro t ht
    obtain ⟨hl,hu⟩ := d.zero_profile g hi ht
    exact ⟨hl,hu.trans_lt (add_lt_add_right ((div_lt_iff₀ (by norm_num : (0:ℝ) < 1.14)).mpr hv) _)⟩

theorem Outside.central_two (p : Outside (log 2) u c)
    (g : Maps.Extension (log 2) (spanT (log 2) u c) σ)
    (hi : Maps.Compatible (log 2) (spanT (log 2) u c) (χ (log 2) u c) σ) :
    CentralProfiles (log 2) (spanT (log 2) u c) 0.0594 0.660 (-2.083) (-2.055) σ := by
  have h := p.axis_two
  have d := Band.two_data p (Ioo_subset_Icc_self h.height)
    (Ioo_subset_Icc_self h.span) (p.span_point Fixed.two)
  exact central_profiles d g hi h.midpoint (by linarith only [h.span.2,h.height.1])

theorem Outside.central_e (p : Outside 1 u c)
    (g : Maps.Extension 1 (spanT 1 u c) σ)
    (hi : Maps.Compatible 1 (spanT 1 u c) (χ 1 u c) σ) :
    CentralProfiles 1 (spanT 1 u c) 0.0974 0.890 (-1.873) (-1.804) σ := by
  have h := p.axis_e
  have d := Band.e_data p (Ioo_subset_Icc_self h.height)
    (Ioo_subset_Icc_self h.span) (p.span_point Fixed.e)
  exact central_profiles d g hi h.midpoint (by linarith only [h.span.2,h.height.1])

/-- Common margins for the central pieces entering the orbit estimates. -/
structure MiddleMargins (L T : ℝ) (σ : ℂ → ℂ) : Prop where
  floor : ∀ t, |t| ≤ 5.5 → -2.43 < profile σ t (T+π) - 2*π
  ceiling : ∀ t, |t| ≤ 5.5 → profile σ t T ∈ Ioo (θ L) (1.732*θ L)
  slope : ∀ t, |t| ≤ 5.5 → |(deriv σ (source σ t T)).im| ≤ 0.13*(deriv σ (source σ t T)).re

theorem CentralProfiles.margins (q : CentralProfiles L T A C s S σ)
    (g : Maps.Extension L T σ) (ha : A ∈ Icc 0 0.13)
    (hl : -2.43 ≤ s-A*5.5) (hc : C ≤ 0.732*θ L) : MiddleMargins L T σ := by
  constructor
  · intro t ht
    have hb := (q.midpoint t (ht.trans (by norm_num))).1
    linarith only [hb,hl,mul_le_mul_of_nonneg_left ht ha.1]
  · intro t ht
    obtain ⟨h₁,h₂⟩ := q.zero t (ht.trans (by norm_num))
    exact ⟨h₁,by linarith only [h₂,hc]⟩
  · intro t ht
    have hh := q.slant t (ht.trans (by norm_num)) T ⟨le_rfl,le_add_of_nonneg_right pi_pos.le⟩
    have hp : 0 < (deriv σ (source σ t T)).re :=
      g.positive _ (point_closedFlat.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
    exact hh.trans (mul_le_mul_of_nonneg_right ha.2 hp.le)

theorem Outside.middle_two (p : Outside (log 2) u c)
    (g : Maps.Extension (log 2) (spanT (log 2) u c) σ)
    (hi : Maps.Compatible (log 2) (spanT (log 2) u c) (χ (log 2) u c) σ) :
    MiddleMargins (log 2) (spanT (log 2) u c) σ :=
  (p.central_two g hi).margins g (by norm_num) (by norm_num)
    (by linarith only [Fixed.two.theta.1])

theorem Outside.middle_e (p : Outside 1 u c)
    (g : Maps.Extension 1 (spanT 1 u c) σ)
    (hi : Maps.Compatible 1 (spanT 1 u c) (χ 1 u c) σ) :
    MiddleMargins 1 (spanT 1 u c) σ :=
  (p.central_e g hi).margins g (by norm_num) (by norm_num)
    (by linarith only [e_bracket.theta.lo])

end TetrationEnergy.Single.Weld
