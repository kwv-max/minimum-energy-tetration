import TetrationEnergy.Single.Rate.Near.FiniteRules
import TetrationEnergy.Single.Height.RecoverUniform

/-! All fixed orders, with the lower threshold allowed to depend on
the order. In particular no single approximant has to be C-infinity. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding
variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j : ℕ}

theorem SmoothRate.allRates (h : SmoothRate s v w K) (hs : 0 < s) : AllRates s v w K :=
  fun _ => ⟨hs,h.1.1,h.1.2.1.mono fun _ hn x hx => (hn x hx).contDiffAt,
    fun i _ => h.2 i⟩

namespace AllRates

theorem const (hs : 0 < s) (hw : AnalyticOnNhd ℝ w K) :
    AllRates s (fun _ => w) w K :=
  fun _ => FiniteRate.const hs hw

theorem comp (hv : AllRates s v w H) (ht : AllRates s t u K) (hK : IsCompact K)
    (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    AllRates s (fun n x => v n (t n x)) (fun x => w (u x)) K :=
  fun j => (hv j).comp (ht j) hK hu hm

theorem within_congr (hv : AllRates s v w K) (hK : UniqueDiffOn ℝ K)
    (he : EqOn w u K) (ht : ∀ᶠ n in atTop, EqOn (v n) (t n) K) (j : ℕ) :
    UniformRate s (fun n => iteratedDerivWithin j (t n) K) (iteratedDerivWithin j u K) K := by
  refine ((hv j).bound j le_rfl).congr ?_ ?_
  · intro x hx
    exact (iteratedDerivWithin_eq_iteratedDeriv hK ((hv j).limit x hx).contDiffAt hx).symm.trans
      (iteratedDerivWithin_congr he hx)
  filter_upwards [ht,(hv j).regular] with n hn ha x hx
  exact (iteratedDerivWithin_eq_iteratedDeriv hK (ha x hx) hx).symm.trans
    (iteratedDerivWithin_congr hn hx)

variable {a b : ℝ}

/-- Only the zeroth order of the speed is needed to start the estimates
for both the normalized time and the inverse. -/
theorem base_estimates (hv : AllRates s v w (Icc 0 1))
    (hw : Speed a b w) (hb : ∀ᶠ n in atTop, Speed a b (v n)) :
    (∃ A > (0:ℝ), ∀ᶠ n in atTop, |time (v n) 1 - time w 1| ≤ A * decay s n) ∧
    UniformRate s (fun n => recoveredAbel (v n)) (recoveredAbel w) (Icc 0 1) ∧
    UniformRate s (fun n => recoveredInverse (v n)) (recoveredInverse w) (Icc (-1) 0) := by
  obtain ⟨C,hC,he⟩ := (hv 0).uniform
  have ha := hw.pos
  have htop := Recover.top_pos hw
  have hh (n : ℕ) : b * (C * decay s n / a^2) = b*(C/a^2) * decay s n := by ring
  refine ⟨⟨C/a^2,by positivity,?_⟩,
    ⟨b*(C/a^2),by positivity,?_⟩,⟨b*(C/a^2),by positivity,?_⟩⟩
  · filter_upwards [hb,he] with n hn hd
    have ht := Recover.time_sub_error hn hw hd (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one
    rw [show time (v n) 0 = 0 by simp [time],show time w 0 = 0 by simp [time],
      sub_zero,sub_zero,sub_zero,mul_one] at ht
    exact ht.trans_eq (by ring)
  · filter_upwards [hb,he] with n hn hd x hx
    exact (Recover.abel_error hn hw hd hx).trans_eq (hh n)
  · filter_upwards [hb,he] with n hn hd x hx
    exact (Recover.inverse_error hn hw hd hx).trans_eq (hh n)

theorem inv (hv : AllRates s v w K) (hK : IsCompact K)
    (hw : ∀ x ∈ K, w x ≠ 0) (hn : ∀ᶠ n in atTop, ∀ x ∈ K, v n x ≠ 0) :
    AllRates s (fun n x => (v n x)⁻¹) (fun x => (w x)⁻¹) K := by
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => x⁻¹) {x | x ≠ 0} :=
    fun _ hx => analyticAt_id.inv hx
  exact (const (hv 0).pos ha).comp hv hK (fun _ hx => hw _ hx)
    (hn.mono fun _ h _ hx => h _ hx)

end AllRates
end TetrationEnergy.Single.Rate
