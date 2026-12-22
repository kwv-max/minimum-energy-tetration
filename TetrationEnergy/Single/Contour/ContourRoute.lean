import TetrationEnergy.Single.Contour.ContourPole

/-!
# Passing through the pole along the prescribed smooth arc

A simple zero of the reflected path and the squared distance margin
suffice on the entire pole arc. The small part is reparametrized by a
square root. The rest is compact and has two uniform strict margins.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Topology Metric MeasureTheory Real
variable {X U : ℂ → ℂ} {γ : ℝ → ℂ} {c κ L T d D a b : ℝ}

def portion (γ : ℝ → ℂ) (a b : ℝ) (r : ℝ) : ℂ := γ (a+(b-a)*r)

private theorem portion_range (hab : a < b) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    a+(b-a)*r ∈ Ioo a b := by
  exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) hr.1),
    by nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hr.2)]⟩

theorem SmoothPiece.portion (h : SmoothPiece γ D) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    SmoothPiece (Contour.portion γ a b) ((b-a)*D) := by
  let u := fun r : ℝ => a+(b-a)*r
  have hc : Continuous u := by unfold u; fun_prop
  have hm : MapsTo u (Ioo 0 1) (Ioo 0 1) :=
    fun _ hr => Ioo_subset_Ioo ha hb (portion_range hab hr)
  have hm' : MapsTo u (Icc 0 1) (Icc 0 1) := by
    have h' := hm.closure hc
    simpa only [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] using h'
  have hd (r : ℝ) : HasDerivAt u (b-a) r := by
    simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (b-a)).const_add a)
  have he (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (Contour.portion γ a b) ((b-a) • deriv γ (u r)) r :=
    (h.diff _ (hm hr)).hasDerivAt.scomp r (hd r)
  refine ⟨mul_nonneg (sub_nonneg.mpr hab.le) h.nonneg,h.cont.comp hc.continuousOn hm',
    fun r hr => (he r hr).differentiableAt,?_,?_⟩
  · exact ((continuousOn_const (c := b-a)).smul (h.smooth.comp hc.continuousOn hm)).congr
      (fun r hr => (he r hr).deriv)
  · intro r hr
    rw [(he _ hr).deriv,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
    exact mul_le_mul_of_nonneg_left (h.speed _ (hm hr)) (sub_nonneg.mpr hab.le)

theorem pole_chain (hκ : 0 < κ) (hx : DiskGeometry T d X)
    (hu : ExteriorMap L κ T d X U) (hγ : SmoothPiece γ D) (hz : γ 0 = 0)
    (hc : 0 < c) (hr : ∀ x ∈ Icc (0:ℝ) 1, ‖γ x‖ < 1)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, (farthest U (γ x))^2 + c*x^2 ≤ κ^2) :
    Chain κ U (exteriorDen T U) 0 (γ 1) := by
  have hD := hγ.nonneg
  let s := 1/(2*(D+1))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := by
    unfold s
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hDs : D*s ≤ 1/2 := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hfirst : Chain κ U (exteriorDen T U) 0 (γ s) := by
    have hrest := hγ.portion le_rfl hs hs'.le
    have he : portion γ 0 s 1 = γ s := by simp [portion]
    rw [← he]
    refine pole_chain_small hκ hx hu hrest (by simp [portion,hz])
      (show 0 < c*s^2 by positivity) ?_ ?_
    · intro x hx'
      have hm : s*x ∈ Ioo (0:ℝ) 1 :=
        ⟨mul_pos hs hx'.1,(mul_lt_of_lt_one_right hs hx'.2).trans hs'⟩
      simp only [portion,zero_add,sub_zero]
      exact (hγ.radial hz hm).trans ((mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hs.le hx'.2.le) hD).trans hDs)
    · intro x hx'
      have hm : s*x ∈ Ioo (0:ℝ) 1 :=
        ⟨mul_pos hs hx'.1,(mul_lt_of_lt_one_right hs hx'.2).trans hs'⟩
      simpa only [portion,zero_add,sub_zero,mul_pow,mul_assoc] using hg _ hm

  obtain ⟨x,hx',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hγ.cont.norm
  have hgap : 0 ≤ κ^2 - c*s^2 := by
    have hd' := hg s ⟨hs,hs'⟩
    exact (sq_nonneg _).trans (le_sub_iff_add_le.mpr hd')
  have hδ : 0 < κ - Real.sqrt (κ^2 - c*s^2) :=
    sub_pos.mpr ((Real.sqrt_lt hgap hκ.le).mpr (sub_lt_self _ (by positivity)))
  have hlast : Chain κ U (exteriorDen T U) (portion γ s 1 0) (portion γ s 1 1) := by
    refine corner_chain hκ hx hu (hγ.portion hs.le hs' le_rfl)
      (sub_pos.mpr (hr _ hx')) hδ ?_ ?_
    · intro r hr'
      have hm := portion_range hs' hr'
      have ht := hmax (show s+(1-s)*r ∈ Icc (0:ℝ) 1 from
        ⟨(hs.trans hm.1).le,hm.2.le⟩)
      change ‖portion γ s 1 r‖ ≤ ‖γ x‖ at ht
      have hpos := mul_nonneg (sub_nonneg.mpr (hr x hx').le) (sub_nonneg.mpr hr'.2.le)
      exact ht.trans (by linarith)
    · intro r hr'
      have hm := portion_range hs' hr'
      have ht := hg (s+(1-s)*r) ⟨hs.trans hm.1,hm.2⟩
      have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hm.1.le 2) hc.le
      rw [sub_sub_cancel]
      exact Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr
        ((add_le_add (le_refl _) hu').trans ht))
  simp [portion] at hlast
  exact hfirst.join hlast

end TetrationEnergy.Single.Contour
