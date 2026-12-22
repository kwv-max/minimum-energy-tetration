import TetrationEnergy.Single.Rate.Rescale.WeightGap

/-! Normalize by the weighted supremum of the first field. A bound on
the difference guarantees control of the second as well. The supremum
need not be attained, so a point above half its value is sufficient. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Metric
open scoped ComplexConjugate

variable {T p A B R c : ℝ} {F G : ℂ → ℂ} {w : ℂ}

theorem window_scale (T p : ℝ) (w : ℂ) (z : ℂ) (hc : 0 ≤ c) :
    window T p w * ‖(c : ℂ) * z‖ = c * (window T p w * ‖z‖) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_left_comm]

theorem Controlled.scale (h : Controlled T p B F) (hc : 0 ≤ c) :
    Controlled T p (c*B) (fun z => (c : ℂ) * F z) := by
  intro z hz
  rw [window_scale T p z _ hc]
  exact mul_le_mul_of_nonneg_left (h z hz) hc

theorem Controlled.transfer (h : Controlled T p B F) (hgap : Controlled T p R (F - G)) :
    Controlled T p (B+R) G := by
  intro z hz
  have hh := (norm_sub_norm_le (G z) (F z)).trans_eq (norm_sub_rev _ _)
  have ht := mul_le_mul_of_nonneg_left hh (window_pos T p hz).le
  rw [mul_sub] at ht
  exact (sub_le_iff_le_add'.mp ht).trans (add_le_add (h z hz) (hgap z hz))

theorem normalize_pair (hF : Controlled T p B F) (hgap : Controlled T p R (F - G))
    (hr : ∀ z ∈ disk, F (conj z) = conj (F z)) (hA : 0 < A)
    (hbad : ¬ (Controlled T p (A + 2*R) F ∧ Controlled T p (A + 2*R) G)) :
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧ w ∈ disk ∧ 0 ≤ w.im ∧ c*A ≤ 1 ∧
      Controlled T p 2 (fun z => (c : ℂ) * F z) ∧
      Controlled T p 2 (fun z => (c : ℂ) * G z) ∧
      1/2 ≤ window T p w * ‖(c : ℂ) * F w‖ := by
  let f := fun z => window T p z * ‖F z‖
  let N := sSup (f '' disk)
  have hR := hgap.nonneg
  have hb : BddAbove (f '' disk) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hF z hz
  have hu : Controlled T p N F := fun z hz => le_csSup hb (mem_image_of_mem _ hz)
  have hv := hu.transfer hgap
  have hN : A + R < N := by
    by_contra! h
    exact hbad ⟨hu.mono (by linarith), hv.mono (by linarith)⟩
  have hn : 0 < N := by linarith
  have hne : (f '' disk).Nonempty := ⟨_, 0, mem_ball_self zero_lt_one, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hl⟩ := exists_lt_of_lt_csSup hne (half_lt_self hn)
  have hh : ∃ w ∈ disk, 0 ≤ w.im ∧ N/2 ≤ f w := by
    rcases le_or_gt 0 z.im with hp | hp
    · exact ⟨z, hz, hp, hl.le⟩
    · refine ⟨conj z, ?_, ?_, ?_⟩
      · simpa [disk, mem_ball_zero_iff] using hz
      · simpa using hp.le
      · simpa only [f, window_conj, hr z hz, Complex.norm_conj] using hl.le
  obtain ⟨w, hw, him, hm⟩ := hh
  have hc := inv_pos.mpr hn
  refine ⟨N⁻¹, w, hc, hw, him, ?_, (hu.scale hc.le).mono ?_, (hv.scale hc.le).mono ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hn]
    linarith
  · rw [inv_mul_cancel₀ hn.ne']
    norm_num
  · rw [inv_mul_le_iff₀ hn]
    linarith
  · rw [window_scale T p w _ hc.le, le_inv_mul_iff₀ hn]
    change N * (1/2) ≤ f w
    linarith

end TetrationEnergy.Single.Rate
