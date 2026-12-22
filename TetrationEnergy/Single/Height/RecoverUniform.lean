import TetrationEnergy.Single.Height.RecoverHeight

/-! Stability of normalized travel times and of their inverses. A single
positive lower bound and finite upper bound suffice for both estimates.
Uniform convergence to a positive limit supplies such bounds eventually. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open MeasureTheory Set Filter Topology Welding

namespace Recover

variable {a b x y h ε : ℝ} {v w : ℝ → ℝ}

theorem time_sub_error (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    |(time v y - time v x) - (time w y - time w x)| ≤ ε/a^2 * (y-x) := by
  rw [time_sub hv hx hy hxy,time_sub hw hx hy hxy,
    ← intervalIntegral.integral_sub (integrable hv hx hy hxy) (integrable hw hx hy hxy),
    ← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hxy)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hxy] at ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 hy.2 (Ioc_subset_Icc_self ht)
  have hv' := hv.pos.trans_le (hv.lower t ht')
  have hw' := hw.pos.trans_le (hw.lower t ht')
  have hprod : a^2 ≤ v t * w t := by
    rw [sq]
    exact mul_le_mul (hv.lower t ht') (hw.lower t ht') hw.pos.le hv'.le
  rw [Real.norm_eq_abs,inv_sub_inv hv'.ne' hw'.ne',abs_div,abs_of_pos (mul_pos hv' hw'),
    abs_sub_comm (w t)]
  exact div_le_div₀ ((abs_nonneg _).trans (hd t ht')) (hd t ht') (sq_pos_of_pos hv.pos) hprod

/-- The left and right intervals enter with complementary weights, so no
factor of two is lost on dividing by the total travel time. -/
theorem abel_error (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hx : x ∈ Icc (0:ℝ) 1) :
    |recoveredAbel v x - recoveredAbel w x| ≤ b * (ε/a^2) := by
  let s := time w x / time w 1
  have hs : s ∈ Icc (0:ℝ) 1 := by
    have ht := (abel_bijective hw).mapsTo hx
    change s - 1 ∈ Icc (-1:ℝ) 0 at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let d := ε/a^2
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hd' : 0 ≤ d := div_nonneg ((abs_nonneg _).trans (hd 0 h₀)) (sq_nonneg _)
  have hl := time_sub_error hv hw hd h₀ hx hx.1
  rw [show time v 0 = 0 by simp [time],show time w 0 = 0 by simp [time],
    sub_zero,sub_zero,sub_zero] at hl
  have hL : |time v x - time w x| ≤ d := hl.trans (mul_le_of_le_one_right hd' hx.2)
  have hR : |(time v 1 - time v x) - (time w 1 - time w x)| ≤ d :=
    (time_sub_error hv hw hd hx h₁ hx.2).trans
      (mul_le_of_le_one_right hd' (by linarith [hx.1]))
  let e := recoveredAbel v x - recoveredAbel w x
  have he : e * time v 1 = (1-s) * (time v x - time w x) -
      s * ((time v 1 - time v x) - (time w 1 - time w x)) := by
    dsimp only [e,recoveredAbel,s]
    field_simp [(time_pos hv).ne',(time_pos hw).ne']
    ring
  have hm : |e| * time v 1 ≤ d := by
    rw [← abs_of_pos (time_pos hv),← abs_mul,he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left hR hs.1)).trans_eq (by ring)
  calc
    |e| ≤ |e| * (b * time v 1) := le_mul_of_one_le_right (abs_nonneg _) (time_bound hv)
    _ = b * (|e| * time v 1) := by ring
    _ ≤ b * (ε/a^2) := mul_le_mul_of_nonneg_left hm (top_pos hv).le

theorem inverse_error (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hh : h ∈ Icc (-1:ℝ) 0) :
    |recoveredInverse v h - recoveredInverse w h| ≤ b * (ε/a^2) :=
  height_error hv hw hd ((inverse_bijective hv).mapsTo hh) ((inverse_bijective hw).mapsTo hh)
    (s := h+1) ⟨by linarith [hh.1],by linarith [hh.2]⟩ (inverse_time hv hh) (inverse_time hw hh)

theorem speed_of_continuous (hc : ContinuousOn v (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < v t) : ∃ a b, Speed a b v := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨y,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  exact ⟨v x,v y,hp x hx,hc,fun _ ht => hmin ht,fun _ ht => hmax ht⟩

variable {ι : Type*} {p : Filter ι} [NeBot p] {F : ι → ℝ → ℝ}

theorem common_bounds (hc : ∀ᶠ i in p, ContinuousOn (F i) (Icc 0 1))
    (ht : TendstoUniformlyOn F v p (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < v t) :
    ∃ a b, Speed a b v ∧ ∀ᶠ i in p, Speed a b (F i) := by
  obtain ⟨a,b,hv⟩ := speed_of_continuous (ht.continuousOn hc.frequently) hp
  have ha := half_pos hv.pos
  refine ⟨a/2,b+a/2,⟨ha,hv.cont,fun t h => (half_le_self hv.pos.le).trans (hv.lower t h),
    fun t h => (hv.upper t h).trans (le_add_of_nonneg_right ha.le)⟩,?_⟩
  filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp ht _ ha] with i hi he
  have he' (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) := abs_lt.mp
    (show |v t - F i t| < a/2 by simpa only [Real.dist_eq] using he t h)
  exact ⟨ha,hi,fun t h => by linarith only [(he' t h).2,hv.lower t h],
    fun t h => by linarith only [(he' t h).1,hv.upper t h]⟩

/-- Uniform recovery for any uniformly convergent family, with continuity
required only eventually. -/
theorem uniform (hc : ∀ᶠ i in p, ContinuousOn (F i) (Icc 0 1))
    (ht : TendstoUniformlyOn F v p (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < v t) :
    TendstoUniformlyOn (fun i => recoveredAbel (F i)) (recoveredAbel v) p (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => recoveredInverse (F i)) (recoveredInverse v) p (Icc (-1) 0) := by
  obtain ⟨a,b,hv,hb⟩ := common_bounds hc ht hp
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in p,
      (∀ x ∈ Icc (0:ℝ) 1, dist (recoveredAbel v x) (recoveredAbel (F i) x) < ε) ∧
      (∀ x ∈ Icc (-1:ℝ) 0, dist (recoveredInverse v x) (recoveredInverse (F i) x) < ε) := by
    have ha := hv.pos
    have hb' := top_pos hv
    let η := (ε/2)*a^2/b
    have hη : 0 < η := by unfold η; positivity
    have hη' : b * (η/a^2) < ε := by
      rw [show b * (η/a^2) = ε/2 by unfold η; field_simp]
      exact half_lt_self hε
    filter_upwards [hb,Metric.tendstoUniformlyOn_iff.mp ht η hη] with i hi he
    have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |v x - F i x| ≤ η := by
      rw [← Real.dist_eq]
      exact (he x hx).le
    exact ⟨fun _ hx => (Real.dist_eq _ _).trans_lt ((abel_error hv hi hd hx).trans_lt hη'),
      fun _ hx => (Real.dist_eq _ _).trans_lt ((inverse_error hv hi hd hx).trans_lt hη')⟩
  exact ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε => (hu ε hε).mono fun _ h => h.1,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => (hu ε hε).mono fun _ h => h.2⟩

end Recover

end TetrationEnergy.Single

