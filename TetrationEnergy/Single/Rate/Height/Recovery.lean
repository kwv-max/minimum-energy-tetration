import TetrationEnergy.Single.Rate.Height.SmoothRate
import TetrationEnergy.Single.Height.Recover

/-! Quantitative recovery of travel times and both normalized coordinates. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.SmoothRate
open Set Filter Welding

variable {s : ℝ} {F : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
variable (hv : SmoothRate s F v (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x)
include hv hp

/-- A speed error with constant C costs C/a² in time and bC/a² in either
normalized coordinate for common positive speed bounds a and b. -/
theorem recovery_estimate :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (∀ x ∈ Icc (0:ℝ) 1, |time (F n) x - time v x| ≤ A * decay s n) ∧
      (∀ x ∈ Icc (0:ℝ) 1, |recoveredAbel (F n) x - recoveredAbel v x| ≤ B * decay s n) ∧
      (∀ x ∈ Icc (-1:ℝ) 0, |recoveredInverse (F n) x - recoveredInverse v x| ≤ B * decay s n) := by
  have hc := hv.1.2.1.mono fun _ ha => ha.continuousOn
  obtain ⟨a,b,h,hb⟩ := Recover.common_bounds hc hv.1.uniform hp
  obtain ⟨C,hC,he⟩ := hv.uniform
  have ha := h.pos
  have hb' := Recover.top_pos h
  refine ⟨C/a^2,b*(C/a^2),by positivity,by positivity,?_⟩
  filter_upwards [hb,he] with n hn hd
  have ht : C * decay s n / a^2 = C/a^2 * decay s n := by ring
  have hu : b * (C * decay s n / a^2) = b*(C/a^2) * decay s n := by rw [ht,mul_assoc]
  refine ⟨?_,fun x hx => (Recover.abel_error hn h hd hx).trans_eq hu,
    fun x hx => (Recover.inverse_error hn h hd hx).trans_eq hu⟩
  intro x hx
  have hs := Recover.time_sub_error hn h hd (left_mem_Icc.mpr zero_le_one) hx hx.1
  rw [show time (F n) 0 = 0 by simp [time],show time v 0 = 0 by simp [time],
    sub_zero,sub_zero,sub_zero,ht] at hs
  exact hs.trans (mul_le_of_le_one_right (by unfold decay; positivity) hx.2)

theorem time_uniform_rate : UniformRate s (fun n => time (F n)) (time v) (Icc 0 1) := by
  obtain ⟨A,_,hA,_,h⟩ := hv.recovery_estimate hp
  exact ⟨A,hA,h.mono fun _ hn => hn.1⟩

theorem time_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |time (F n) 1 - time v 1| ≤ C * decay s n := by
  obtain ⟨C,hC,h⟩ := hv.time_uniform_rate hp
  exact ⟨C,hC,h.mono fun _ hn => hn 1 (right_mem_Icc.mpr zero_le_one)⟩

theorem abel_rate :
    UniformRate s (fun n => recoveredAbel (F n)) (recoveredAbel v) (Icc 0 1) := by
  obtain ⟨_,B,_,hB,h⟩ := hv.recovery_estimate hp
  exact ⟨B,hB,h.mono fun _ hn => hn.2.1⟩

theorem inverse_rate :
    UniformRate s (fun n => recoveredInverse (F n)) (recoveredInverse v) (Icc (-1) 0) := by
  obtain ⟨_,B,_,hB,h⟩ := hv.recovery_estimate hp
  exact ⟨B,hB,h.mono fun _ hn => hn.2.2⟩

end TetrationEnergy.Single.Rate.SmoothRate
