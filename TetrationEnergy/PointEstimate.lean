import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! 길이 1인 구간의 L² 점 추정. 절대연속 대표의 적분 항등식을 쓴다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Point
open MeasureTheory Set

private theorem unit_const (a : ℝ) :
    (∫ _x : ℝ in Icc 0 1, a) = a := by
  simp [Measure.real, Real.volume_Icc]

private theorem cint (a : ℝ) : IntegrableOn (fun _ : ℝ => a) (Icc 0 1) :=
  integrableOn_const (by simp [Real.volume_Icc])

theorem mean_abs_le {u : ℝ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hu : IntegrableOn u (Icc 0 1)) (hs : IntegrableOn (fun x => u x ^ 2) (Icc 0 1))
    (he : (∫ x in Icc 0 1, u x ^ 2) ≤ A ^ 2) :
    (∫ x in Icc 0 1, |u x|) ≤ A := by
  let a := ∫ x in Icc 0 1, |u x|
  have h := setIntegral_mono_on (hu.abs.const_mul (2*a)) (hs.add (cint (a^2)))
    measurableSet_Icc (fun x _ => show 2*a*|u x| ≤ u x ^ 2 + a ^ 2 by
      nlinarith [sq_nonneg (|u x| - a), sq_abs (u x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hs (cint (a^2)), unit_const] at h
  change 2*a*a ≤ _ at h
  change a ≤ A
  nlinarith

theorem eval_le {u v : ℝ → ℝ} {m A B : ℝ} (hm : m ∈ Icc (0:ℝ) 1)
    (hu : IntegrableOn u (Icc 0 1)) (hv : IntegrableOn v (Icc 0 1))
    (hu2 : IntegrableOn (fun x => u x ^ 2) (Icc 0 1))
    (hv2 : IntegrableOn (fun x => v x ^ 2) (Icc 0 1))
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (heu : (∫ x in Icc 0 1, u x ^ 2) ≤ A ^ 2)
    (hev : (∫ x in Icc 0 1, v x ^ 2) ≤ B ^ 2)
    (hac : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      u y - u x = ∫ t in Ioc x y, v t) :
    |u m| ≤ A + B := by
  have step (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1)
      (hxy : x ≤ y) : |u y - u x| ≤ B := by
    rw [hac x hx y hy hxy, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have sub : Ioc x y ⊆ Icc (0:ℝ) 1 :=
      fun _ ht => ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩
    have hm' := setIntegral_mono_set hv.norm
      (Filter.Eventually.of_forall fun t => norm_nonneg (v t)) (Filter.Eventually.of_forall sub)
    apply hm'.trans
    simpa only [Real.norm_eq_abs] using mean_abs_le hb hv hv2 hev
  have pt (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |u m| ≤ |u x| + B := by
    have hd : |u m - u x| ≤ B := by
      rcases le_total x m with h | h
      · exact step x hx m hm h
      · rw [abs_sub_comm]; exact step m hm x hx h
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp hd).1, neg_le_abs (u x)],
      by linarith [(abs_le.mp hd).2, le_abs_self (u x)]⟩)
  have h := setIntegral_mono_on (cint |u m|) (hu.abs.add (cint B)) measurableSet_Icc pt
  simp only [Pi.add_apply] at h
  rw [unit_const, integral_add hu.abs (cint B), unit_const] at h
  exact h.trans (add_le_add (mean_abs_le ha hu hu2 heu) le_rfl)

end TetrationEnergy.Point
