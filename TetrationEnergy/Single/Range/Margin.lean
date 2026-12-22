import TetrationEnergy.Single.Geometry.MapsAtlas

/-!
# Margin on the chart overlap from scalar endpoint estimates

A fixed-point certificate and the three numerical endpoint bounds suffice.
The boundary order and both central angle conditions come from the shape.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real Fixed Maps Warp
open scoped ComplexConjugate

variable {L κ T : ℝ} {σ : ℂ → ℂ} {z : ℂ}

/-- The conclusion of `Maps.endpoint_estimates`, independent of the choice of base. -/
abbrev Endpoints (L κ : ℝ) : Prop :=
  gauge (P L) ≤ κ - 0.12 ∧ ‖P L‖ ≤ 1.78 ∧ 1 + 1.25*‖P L‖ ≤ (κ - 0.03)^2

private theorem left_tail (h : Certificate L) (he : Endpoints L κ) (hz : z.re ≤ -5) :
    gauge (J₀ L z) ≤ κ - 0.03 ∧
    gauge (Complex.exp ((L:ℂ) * J₀ L z)) ≤ κ - 0.03 := by
  have hd := Contour.coordinate_tail (by linarith [h.Y_range.1] : 0 < Y L) hz
  have bound {w : ℂ} (hw : ‖w - P L‖ ≤ 0.09) : gauge w ≤ κ - 0.03 :=
    (gauge_translate hw).trans (by linarith only [he.1])
  refine ⟨bound (hd.trans (by linarith only [h.Y_range.2])), bound ?_⟩
  let w := (L:ℂ) * (J₀ L z - P L)
  have hw : ‖w‖ ≤ 0.03 := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.root.Lpos.le]
    linarith only [mul_le_mul_of_nonneg_left hd h.root.Lpos.le, h.root.theta_eq, h.theta.2]
  have hexp : ‖Complex.exp w - 1‖ ≤ 0.031 := by
    have hr := Complex.norm_exp_sub_one_sub_id_le (hw.trans (by norm_num))
    linarith only [norm_le_norm_sub_add (Complex.exp w - 1) w, hr, hw,
      pow_le_pow_left₀ (norm_nonneg _) hw 2]
  rw [show (L:ℂ) * J₀ L z = (L:ℂ) * P L + w by unfold w; ring,
    Complex.exp_add, h.root.fixed, ← mul_sub_one, norm_mul]
  exact (mul_le_mul he.2.1 hexp (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem tails (h : Certificate L) (he : Endpoints L κ) (hz : 5 ≤ |z.re|) :
    gauge (J₀ L z) ≤ κ - 0.03 ∧
    gauge (Complex.exp ((L:ℂ) * J₀ L z)) ≤ κ - 0.03 := by
  rcases le_abs.mp hz with hr|hl
  · have hh := left_tail (z := -conj z) h he (by simpa using hr)
    simpa only [J_reflect, gauge_conj,
      show (L:ℂ) * conj (J₀ L z) = conj ((L:ℂ) * J₀ L z) by simp, Complex.exp_conj] using hh
  exact left_tail h he (by linarith)

private theorem lower (s : Orbit.Shape L T σ) (he : Endpoints L κ) (x : ℝ) :
    gauge (J₀ L (point x (profile σ x (T-π)))) ≤ κ - 0.03 := by
  rw [s.lower_edge]
  let y := Welded.inputReal σ T x
  rcases le_total 5 |y| with ht|ht
  · exact (tails s.certificate he (by rw [point_re]; exact ht)).2
  refine central_step s.certificate (by rw [point_im]; exact floor_of_shape s y ht)
    ?_ (he.1.trans (by linarith)) he.2.2
  have hn := s.regularX (v := source σ y (T+π))
    (point_closedFlat.mpr (left_mem_Icc.mpr (by linarith [pi_pos])))
  rw [← Complex.exp_periodic.sub_eq, s.horizontal.source_spec y
    (Ioo_subset_Icc_self (Orbit.h₁ T))] at hn
  have hd : point y (profile σ y (T+π) - 2*π) = down (point y (profile σ y (T+π))) :=
    Complex.ext (by simp) (by simp)
  rw [show Welded.inputReal σ T x = y from rfl, hd]
  exact hn

theorem closed_margin (s : Orbit.Shape L T σ) (he : Endpoints L κ) :
    closure (X L T σ '' disk ∩ image L (X L T σ) '' disk) ⊆
      {z | gauge z ≤ κ - 0.03} := by
  rw [s.overlap_eq]
  apply closure_minimal _ (isClosed_le gauge_continuous continuous_const)
  rintro _ ⟨z,hz,rfl⟩
  have hb := s.horizontal.graph_continuous (Orbit.hneg T)
  have ht := (s.horizontal.graph_continuous (Orbit.h₂ T)).sub (continuous_const (y := 2*π))
  refine gauge_on_band hb ht (fun _ hw => J_analytic L (s.regularU (overlap_edges s.order hw)))
    (by norm_num : (0:ℝ) ≤ 5.5) (fun x _ => lower s he x) ?_
    (fun _ hw => (tails s.certificate he (le_trans (by norm_num) hw)).1) z hz
  intro x hx
  refine (sector_gauge s.certificate (by rw [point_im]; exact upper_of_shape s x hx)
    (s.regularU (overlap_edges s.order ?_))).trans (he.1.trans (by linarith))
  rw [point_closedBand]
  exact right_mem_Icc.mpr (s.order x).overlap.le

theorem margin (s : Orbit.Shape L T σ) (he : Endpoints L κ) :
    closure (X L T σ '' disk ∩ image L (X L T σ) '' disk) ⊆ tube κ :=
  fun _ hz => lt_of_le_of_lt (closed_margin s he hz) (sub_lt_self κ (by norm_num : (0:ℝ) < 0.03))

end TetrationEnergy.Single.RangeProof
