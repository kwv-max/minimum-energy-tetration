import TetrationEnergy.Single.Rate.Height.SmoothUpTo
import TetrationEnergy.Single.Rate.Height.UniformRules

/-! Fixed-order estimates under products and composition, including
the endpoints of a compact interval. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.SmoothRate
open Set Filter Topology

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j k : ℕ}

namespace UpTo

theorem add_zero (hv : UpTo s j v w K) (ht : UpTo s j t u K) (hK : IsCompact K) :
    UpTo s 0 (fun n x => v n x + t n x) (fun x => w x + u x) K :=
  zero (hv.1.add_zero ht.1 hK) (hv.uniform.add ht.uniform)

theorem mul_zero (hv : UpTo s j v w K) (ht : UpTo s j t u K) (hK : IsCompact K) :
    UpTo s 0 (fun n x => v n x * t n x) (fun x => w x * u x) K :=
  zero (hv.1.mul_zero ht.1 hK) (hv.uniform.mul ht.uniform hK
    hv.1.1.continuousOn ht.1.1.continuousOn hv.1.uniform)

theorem comp_zero (hv : UpTo s j v w H) (ht : UpTo s j t u K) (hK : IsCompact K)
    (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    UpTo s 0 (fun n x => v n (t n x)) (fun x => w (u x)) K :=
  zero (hv.1.comp_zero ht.1 hK hu hm) (hv.uniform.comp ht.uniform hK
    hv.1.1 ht.1.1.continuousOn hu hm ht.1.uniform)

theorem add (hv : UpTo s j v w K) (ht : UpTo s j t u K) (hK : IsCompact K) :
    UpTo s j (fun n x => v n x + t n x) (fun x => w x + u x) K := by
  induction j generalizing v w t u with
  | zero => exact hv.add_zero ht hK
  | succ j ih =>
    refine (hv.add_zero ht hK).next_order (ih hv.derivative ht.derivative)
      (fun x hx => SmoothLimit.UpTo.add_germ (hv.1.1 x hx) (ht.1.1 x hx)) ?_
    filter_upwards [hv.1.2.1,ht.1.2.1] with n hn hn' x hx
    exact SmoothLimit.UpTo.add_germ (hn x hx) (hn' x hx)

theorem mul (hv : UpTo s j v w K) (ht : UpTo s j t u K) (hK : IsCompact K) :
    UpTo s j (fun n x => v n x * t n x) (fun x => w x * u x) K := by
  induction j generalizing v w t u with
  | zero => exact hv.mul_zero ht hK
  | succ j ih =>
    have h₁ := ih hv.derivative (ht.mono (Nat.le_succ j))
    have h₂ := ih (hv.mono (Nat.le_succ j)) ht.derivative
    refine (hv.mul_zero ht hK).next_order (h₁.add h₂ hK)
      (fun x hx => SmoothLimit.UpTo.mul_germ (hv.1.1 x hx) (ht.1.1 x hx)) ?_
    filter_upwards [hv.1.2.1,ht.1.2.1] with n hn hn' x hx
    exact SmoothLimit.UpTo.mul_germ (hn x hx) (hn' x hx)

theorem comp (hv : UpTo s j v w H) (ht : UpTo s j t u K) (hK : IsCompact K)
    (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    UpTo s j (fun n x => v n (t n x)) (fun x => w (u x)) K := by
  induction j generalizing v w with
  | zero => exact hv.comp_zero ht hK hu hm
  | succ j ih =>
    have hh := ih hv.derivative (ht.mono (Nat.le_succ j))
    refine (hv.comp_zero ht hK hu hm).next_order (hh.mul ht.derivative hK)
      (fun x hx => SmoothLimit.UpTo.comp_germ (hv.1.1 _ (hu hx)) (ht.1.1 x hx)) ?_
    filter_upwards [hv.1.2.1,ht.1.2.1,hm] with n hn hn' hmn x hx
    exact SmoothLimit.UpTo.comp_germ (hn _ (hmn hx)) (hn' x hx)

end UpTo

theorem comp (hv : SmoothRate s v w H) (ht : SmoothRate s t u K)
    (hK : IsCompact K) (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    SmoothRate s (fun n x => v n (t n x)) (fun x => w (u x)) K :=
  of_upTo fun j => (hv.upTo j).comp (ht.upTo j) hK hu hm

end TetrationEnergy.Single.Rate.SmoothRate
