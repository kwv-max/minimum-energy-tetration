import TetrationEnergy.Single.Rate.Near.AllRates
import TetrationEnergy.Single.Height.FiniteFlow

/-! Transfer quantitative control of the speed to the primitive and its
inverse. At order j+1 only j derivatives of the ODE are used. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.AllRates
open Set Filter Topology Welding
variable {a b s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ}
variable (hv : AllRates s v w (Icc 0 1))
  (hw : Speed a b w) (hb : ∀ᶠ n in atTop, Speed a b (v n))
include hv hw hb

/-- The differentiability orders can grow on a different scale from the error index. -/
theorem abelAt {o : ℕ → ℕ} (ho : Tendsto o atTop atTop) (hc : ∀ n : ℕ, ContDiff ℝ (o n) (v n))
    (ha : AnalyticOnNhd ℝ (recoveredAbel w) (Icc 0 1))
    (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 x, deriv (recoveredAbel w) y = (w y)⁻¹ / time w 1) :
    AllRates s (fun n => recoveredAbel (v n)) (recoveredAbel w) (Icc 0 1) := by
  obtain ⟨hτ,he,_⟩ := hv.base_estimates hw hb
  have ht : AllRates s (fun n (_:ℝ) => time (v n) 1) (fun _ => time w 1) (Icc 0 1) :=
    fun _ => FiniteRate.scalars (hv 0).pos hτ
  have hr := ht.inv isCompact_Icc (fun _ _ => (Recover.time_pos hw).ne')
    (hb.mono fun _ hn _ _ => (Recover.time_pos hn).ne')
  have hi := hv.inv isCompact_Icc (fun _ hx => (hw.pos.trans_le (hw.lower _ hx)).ne')
    (hb.mono fun _ hn _ hx => (hn.pos.trans_le (hn.lower _ hx)).ne')
  have hreg (j : ℕ) :
      ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ j (recoveredAbel (v n)) x := by
    filter_upwards [hb,ho.eventually (eventually_ge_atTop j)] with n hn hj
    obtain ⟨_,_,hs,_,h⟩ := Recover.finite_abel_interval hn (hc n)
    exact fun x hx => (h x (hs hx)).1.of_le (by exact_mod_cast hj.trans (Nat.le_succ (o n)))
  intro j
  cases j with
  | zero => exact FiniteRate.zero (hv 0).pos ha (hreg 0) he
  | succ j =>
    refine FiniteRate.next ha (hreg _) he ((hi j).mul (hr j) isCompact_Icc) ?_ ?_
    · intro x hx
      filter_upwards [hd x hx] with y hy
      exact hy.trans (div_eq_mul_inv _ _)
    filter_upwards [hb] with n hn x hx
    obtain ⟨_,_,hs,_,h⟩ := Recover.finite_abel_interval hn (hc n)
    filter_upwards [isOpen_Ioo.eventually_mem (hs hx)] with y hy
    exact (h y hy).2.2.deriv.trans (div_eq_mul_inv _ _)

theorem abel (hc : ∀ n : ℕ, ContDiff ℝ n (v n))
    (ha : AnalyticOnNhd ℝ (recoveredAbel w) (Icc 0 1))
    (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 x, deriv (recoveredAbel w) y = (w y)⁻¹ / time w 1) :
    AllRates s (fun n => recoveredAbel (v n)) (recoveredAbel w) (Icc 0 1) :=
  hv.abelAt hw hb (o:=id) tendsto_id hc ha hd

theorem inverseAt {o : ℕ → ℕ} (ho : Tendsto o atTop atTop) (ha : AnalyticOnNhd ℝ u (Icc (-1) 0))
    (hu : EqOn u (recoveredInverse w) (Icc (-1) 0))
    (ht : ∀ᶠ n in atTop, EqOn (t n) (recoveredInverse (v n)) (Icc (-1) 0))
    (hreg : ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (o n+1 : ℕ) (t n) x)
    (he : ∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv u y = time w 1 * w (u y))
    (hf : ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 0,
      ∀ᶠ y in 𝓝 x, deriv (t n) y = time (v n) 1 * v n (t n y)) :
    AllRates s t u (Icc (-1) 0) := by
  obtain ⟨hτ,_,hi⟩ := hv.base_estimates hw hb
  have hr := hi.congr hu.symm (ht.mono fun _ hn => hn.symm)
  have hm : MapsTo u (Icc (-1) 0) (Icc 0 1) :=
    fun _ hx => by rw [hu hx]; exact (Recover.inverse_bijective hw).mapsTo hx
  have hn : ∀ᶠ n in atTop, MapsTo (t n) (Icc (-1) 0) (Icc 0 1) := by
    filter_upwards [ht,hb] with n ht' hb' x hx
    rw [ht' hx]
    exact (Recover.inverse_bijective hb').mapsTo hx
  have hder (j : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ j (t n) x :=
    (hreg.and (ho.eventually (eventually_ge_atTop j))).mono fun n h x hx =>
      (h.1 x hx).of_le (by exact_mod_cast h.2.trans (Nat.le_succ (o n)))
  intro j
  induction j with
  | zero => exact FiniteRate.zero (hv 0).pos ha (hder 0) hr
  | succ j ih =>
    have hsc := FiniteRate.scalars (j := j) (K := Icc (-1) 0) (hv 0).pos hτ
    exact FiniteRate.next ha (hder _) hr
      (hsc.mul ((hv j).comp ih isCompact_Icc hm hn) isCompact_Icc) he hf

theorem inverse (ha : AnalyticOnNhd ℝ u (Icc (-1) 0))
    (hu : EqOn u (recoveredInverse w) (Icc (-1) 0))
    (ht : ∀ᶠ n in atTop, EqOn (t n) (recoveredInverse (v n)) (Icc (-1) 0))
    (hreg : ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (n+1 : ℕ) (t n) x)
    (he : ∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv u y = time w 1 * w (u y))
    (hf : ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 0,
      ∀ᶠ y in 𝓝 x, deriv (t n) y = time (v n) 1 * v n (t n y)) :
    AllRates s t u (Icc (-1) 0) :=
  hv.inverseAt hw hb (o:=id) tendsto_id ha hu ht hreg he hf

end TetrationEnergy.Single.Rate.AllRates
