import TetrationEnergy.Single.Height.HeightFlowInverse

/-!
# Stability of travel time

Uniform convergence to a positive speed controls the entire primitive,
including the normalization factor in the analytic height equation.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Recover
open Set Filter Topology Welding

variable {ι : Type*} {p : Filter ι} [NeBot p] {F : ι → ℝ → ℝ} {v : ℝ → ℝ}

theorem uniform_time (hc : ∀ᶠ i in p, ContinuousOn (F i) (Icc 0 1))
    (ht : TendstoUniformlyOn F v p (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    TendstoUniformlyOn (fun i => time (F i)) (time v) p (Icc 0 1) := by
  obtain ⟨a,_,hv,hb⟩ := common_bounds hc ht hp
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε/2*a^2
  have ha := hv.pos
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hb,Metric.tendstoUniformlyOn_iff.mp ht η hη] with i hi he
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |v x - F i x| ≤ η := by
    rw [← Real.dist_eq]
    exact (he x hx).le
  intro x hx
  have hs := time_sub_error hv hi hd (left_mem_Icc.mpr zero_le_one) hx hx.1
  have hη' : η / a^2 = ε/2 := mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')
  rw [show time v 0 = 0 by simp [time],show time (F i) 0 = 0 by simp [time],
    sub_zero,sub_zero,sub_zero,hη'] at hs
  rw [Real.dist_eq]
  exact hs.trans_lt ((mul_le_of_le_one_right (half_pos hε).le hx.2).trans_lt (half_lt_self hε))

theorem time_tendsto (hc : ∀ᶠ i in p, ContinuousOn (F i) (Icc 0 1))
    (ht : TendstoUniformlyOn F v p (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    Tendsto (fun i => time (F i) 1) p (𝓝 (time v 1)) :=
  (uniform_time hc ht hp).tendsto_at (right_mem_Icc.mpr zero_le_one)

end TetrationEnergy.Single.Recover
