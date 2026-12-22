import TetrationEnergy.Single.Height.SmoothRules

/-! Uniform convergence in every derivative for real analytic functions.
For a scalar autonomous flow, convergence in order zero suffices once
the vector fields converge in every order. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.SmoothLimit
open Set Filter Topology

variable {K H : Set ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {c : ℕ → ℝ} {d : ℝ}

theorem uniform (h : SmoothLimit t u K) : TendstoUniformlyOn t u atTop K :=
  (h.upTo 0).uniform

theorem mono (h : SmoothLimit t u K) (hs : H ⊆ K) : SmoothLimit t u H :=
  ⟨h.1.mono hs,h.2.1.mono (fun _ ha => ha.mono hs),fun j => (h.2.2 j).mono hs⟩

theorem derivative (h : SmoothLimit t u K) : SmoothLimit (fun n => deriv (t n)) (deriv u) K :=
  of_upTo fun j => (h.upTo (j+1)).derivative

theorem const (h : AnalyticOnNhd ℝ u K) : SmoothLimit (fun _ => u) u K :=
  ⟨h,Eventually.of_forall (fun _ => h),fun _ _ hs =>
    Eventually.of_forall fun _ _ _ => refl_mem_uniformity hs⟩

theorem scalars (hc : Tendsto c atTop (𝓝 d)) :
    SmoothLimit (fun n _ => c n) (fun _ => d) K := by
  refine ⟨analyticOnNhd_const,Eventually.of_forall fun _ => analyticOnNhd_const,?_⟩
  rintro (_|j)
  · simpa only [iteratedDeriv_zero] using hc.tendstoUniformlyOn_const K
  intro s hs
  apply Eventually.of_forall
  intro n x _
  simp only [iteratedDeriv_const, Nat.succ_ne_zero, if_false]
  exact refl_mem_uniformity hs

theorem add (hv : SmoothLimit v w K) (ht : SmoothLimit t u K) (hK : IsCompact K) :
    SmoothLimit (fun n x => v n x + t n x) (fun x => w x + u x) K :=
  of_upTo fun j => (hv.upTo j).add (ht.upTo j) hK

theorem mul (hv : SmoothLimit v w K) (ht : SmoothLimit t u K) (hK : IsCompact K) :
    SmoothLimit (fun n x => v n x * t n x) (fun x => w x * u x) K :=
  of_upTo fun j => (hv.upTo j).mul (ht.upTo j) hK

/-- Composition only needs the domain compact once the ranges are known. -/
theorem comp (hv : SmoothLimit v w H) (ht : SmoothLimit t u K)
    (hK : IsCompact K) (_hH : IsCompact H) (hu : MapsTo u K H)
    (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    SmoothLimit (fun n x => v n (t n x)) (fun x => w (u x)) K :=
  of_upTo fun j => (hv.upTo j).comp (ht.upTo j) hK hu hm

/-- Local ODE identities at all points of the compact set include
the full derivative information at its endpoints. -/
theorem flow (hv : SmoothLimit v w H) (hc : Tendsto c atTop (𝓝 d))
    (hK : IsCompact K) (_hH : IsCompact H) (ha : AnalyticOnNhd ℝ u K)
    (hb : ∀ᶠ n in atTop, AnalyticOnNhd ℝ (t n) K) (hu : MapsTo u K H)
    (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) (ht : TendstoUniformlyOn t u atTop K)
    (he : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, deriv u y = d*w (u y))
    (hf : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, deriv (t n) y = c n*v n (t n y)) :
    SmoothLimit t u K := by
  have h₀ := UpTo.zero ha hb ht
  refine of_upTo fun j => ?_
  induction j with
  | zero => exact h₀
  | succ j ih =>
    have hw := (hv.upTo j).comp ih hK hu hm
    have hs := (scalars (K := K) hc).upTo j
    exact h₀.next_order (hs.mul hw hK) he hf

end TetrationEnergy.Single.SmoothLimit
