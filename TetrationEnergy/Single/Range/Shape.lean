import TetrationEnergy.Single.Band.BandCeiling
import TetrationEnergy.Single.Fixed.Branch.FixedGComparison

/-! Shape of the extended strip from bounds on its central height.
The angles on the lower row follow from the general overlap theorem. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Complex Set Weld Warp Fixed Band
open Fixed.Gluing (period)
open scoped Real

variable {L c T A b : ℝ} {u : Weld.Cb}

private theorem lower_row (d : Band.Data L u c T A)
    (ha : middle L u c T < -1.77)
    (hb : -2.43 ≤ middle L u c T - A*5.5)
    (hc : -1.55 < middle L u c T - A*b + θ L)
    (hcut : 8.5 ≤ 1.14*b) {x : ℝ} (hx : |x| ≤ 8.5) :
    (extended L u c (point x (T-π))).im ∈ Ioo (-1.55) (-0.03) := by
  have hm : point x (T-π) ∈ Maps.slab T := point_closedFlat.mpr (Orbit.hneg T)
  have hg : gap u c (point x (T-π)) < 0 := by
    rw [gap,point_im,point_re]
    linarith only [d.tau_lower x,d.upper_height,Real.pi_gt_three]
  have hbase := d.core_base hx (right_mem_Icc.mpr (le_add_of_nonneg_right Real.pi_pos.le))
  have hr := (d.basic_re hbase).1
  rw [point_re] at hr
  let w := Φ L u c (point x (T+π)) - period
  have hw : |w.re| ≤ b := by
    rw [show w.re = (Φ L u c (point x (T+π))).re by simp [w,Gluing.period_re]]
    linarith only [hx,hr,hcut]
  have hh : middle L u c T - A*|w.re| ≤ w.im ∧ w.im ≤ middle L u c T := by
    simp only [w,sub_re,Gluing.period_re,sub_zero,sub_im,period_im]
    exact d.middle_row hx
  have hu := hh.2.trans ha.le
  have hz : w ∈ Gluing.region := by
    rcases le_total |w.re| 3 with hsmall | hbig
    · have hle : |w.re| ≤ 5.5 := by linarith only [hsmall]
      refine Or.inl (abs_le.mpr ⟨?_,by linarith only [hu]⟩)
      linarith only [hb,hh.1,mul_le_mul_of_nonneg_left hle d.A_range.1]
    exact Or.inr hbig
  have hl : -1.55 < w.im + θ L := by
    linarith only [hc,hh.1,mul_le_mul_of_nonneg_left hw d.A_range.1]
  have hy : -π < w.im := by linarith only [hl,d.cert.theta.2,Real.pi_gt_three]
  obtain ⟨h1,h2⟩ := d.cert.G_overlap_angles hz hy hu
  rw [(d.single_lower (slab_subset T hm) hg (by rwa [point_re])).1,
    point_add_period,Gluing.down,add_im,mul_I_im,ofReal_re]
  exact ⟨hl.trans_le h1,h2⟩

private theorem shape_of_cut (d : Band.Data L u c T A)
    (ha : middle L u c T < -1.77)
    (hb : -2.43 ≤ middle L u c T - A*5.5)
    (hc : -1.55 < middle L u c T - A*b + θ L)
    (hcut : 8.5 ≤ 1.14*b) : Orbit.Shape L T (extended L u c) := by
  have low {t : ℝ} (ht : |t| ≤ 5.5) :
      profile (extended L u c) t (T-π) ∈ Ioo (-1.55) (-0.03) :=
    lower_row d ha hb hc hcut (d.source_core ht (Orbit.hneg T)).le
  have ho : Maps.Ordered L T (extended L u c) := by
    apply Maps.Ordered.of_bounds d.extension (H := -1.77)
    · intro r hr
      have hl := low hr
      exact ⟨by linarith only [(d.middle_profile hr).2,ha,abs_nonneg r],
        ⟨by linarith only [hl.1],hl.2⟩,d.upper_profile hr,(d.zero_row hr).1⟩
    exact fun _ hr _ hy => (d.far hr (Ioo_subset_Icc_self hy)).1
  refine ⟨⟨ho,d.seam⟩,fun _ ht => ⟨lt_trans (low ht).2 (by norm_num),
    (d.upper_profile ht).1,(d.zero_row ht).1⟩,?_,d.ceiling,fun _ ht => (d.zero_row ht).2,
    fun _ ht _ hy => d.far ht (Ioo_subset_Icc_self hy)⟩
  intro t ht
  apply le_trans _ (d.middle_profile ht).1
  unfold Orbit.floorHeight
  linarith only [hb,le_max_left 0 (|t|-5),mul_le_mul_of_nonneg_left ht d.A_range.1]

theorem shape (d : Band.Data L u c T A)
    (ha : Band.middle L u c T < -1.77)
    (hb : -2.43 ≤ Band.middle L u c T - A*5.5)
    (hc : -1.55 < Band.middle L u c T - A*7.6 + Fixed.θ L) :
    Orbit.Shape L T (Band.extended L u c) :=
  shape_of_cut d ha hb hc (by norm_num)

/-- The real coordinate stays below 7.5 in absolute value. On this smaller
interval the slope and angle bounds already give the lower angular margin. -/
theorem shape_of_middle (d : Band.Data L u c T A)
    (ha : Band.middle L u c T < -1.77)
    (hb : -2.43 ≤ Band.middle L u c T - A*5.5) :
    Orbit.Shape L T (Band.extended L u c) :=
  shape_of_cut (b := 7.5) d ha hb (by linarith only [hb,d.A_range.2,d.cert.theta.1])
    (by norm_num)

end TetrationEnergy.Single.RangeProof
