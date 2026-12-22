import TetrationEnergy.Single.Height.SmoothBase

/-! Differentiate once on a neighborhood, then use the rules one
order lower. Germ equality is needed because the compact set may
contain endpoints and isolated points. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.SmoothLimit.UpTo
open Set Filter Topology

variable {K H : Set ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {j : ℕ}

theorem derivative (h : UpTo (j+1) v w K) :
    UpTo j (fun n => deriv (v n)) (deriv w) K := by
  refine ⟨h.1.deriv,h.2.1.mono fun _ ha => ha.deriv,fun k hk => ?_⟩
  simpa only [iteratedDeriv_succ'] using h.2.2 (k+1) (Nat.succ_le_succ hk)

theorem next_order (ht : UpTo 0 t u K) (hv : UpTo j v w K)
    (he : ∀ x ∈ K, deriv u =ᶠ[𝓝 x] w)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ K, deriv (t n) =ᶠ[𝓝 x] v n) :
    UpTo (j+1) t u K := by
  refine ⟨ht.1,ht.2.1,?_⟩
  rintro (_|k) hk
  · exact ht.2.2 0 le_rfl
  simp only [iteratedDeriv_succ']
  have hh := hv.2.2 k (Nat.le_of_succ_le_succ hk)
  apply (hh.congr_right (g := iteratedDeriv k (deriv u))
    (fun x hx => ((he x hx).iteratedDeriv_eq k).symm)).congr
  exact hf.mono fun _ hn x hx => ((hn x hx).iteratedDeriv_eq k).symm

theorem add_germ {x : ℝ} (ha : AnalyticAt ℝ w x) (hb : AnalyticAt ℝ u x) :
    deriv (fun y => w y + u y) =ᶠ[𝓝 x] fun y => deriv w y + deriv u y := by
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt] with y hy hy'
  exact deriv_fun_add hy.differentiableAt hy'.differentiableAt

theorem mul_germ {x : ℝ} (ha : AnalyticAt ℝ w x) (hb : AnalyticAt ℝ u x) :
    deriv (fun y => w y * u y) =ᶠ[𝓝 x] fun y => deriv w y * u y + w y * deriv u y := by
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt] with y hy hy'
  exact deriv_fun_mul hy.differentiableAt hy'.differentiableAt

theorem comp_germ {x : ℝ} (ha : AnalyticAt ℝ w (u x)) (hb : AnalyticAt ℝ u x) :
    deriv (fun y => w (u y)) =ᶠ[𝓝 x] fun y => deriv w (u y) * deriv u y := by
  filter_upwards [hb.continuousAt.eventually ha.eventually_analyticAt,hb.eventually_analyticAt]
    with y hy hy'
  exact (hy.differentiableAt.hasDerivAt.comp y hy'.differentiableAt.hasDerivAt).deriv

theorem add (hv : UpTo j v w K) (ht : UpTo j t u K) (hK : IsCompact K) :
    UpTo j (fun n x => v n x + t n x) (fun x => w x + u x) K := by
  induction j generalizing v w t u with
  | zero => exact hv.add_zero ht hK
  | succ j ih =>
    refine (hv.add_zero ht hK).next_order (ih hv.derivative ht.derivative)
      (fun x hx => add_germ (hv.1 x hx) (ht.1 x hx)) ?_
    filter_upwards [hv.2.1,ht.2.1] with n hn hn' x hx
    exact add_germ (hn x hx) (hn' x hx)

theorem mul (hv : UpTo j v w K) (ht : UpTo j t u K) (hK : IsCompact K) :
    UpTo j (fun n x => v n x * t n x) (fun x => w x * u x) K := by
  induction j generalizing v w t u with
  | zero => exact hv.mul_zero ht hK
  | succ j ih =>
    have h₁ := ih hv.derivative (ht.mono (Nat.le_succ j))
    have h₂ := ih (hv.mono (Nat.le_succ j)) ht.derivative
    refine (hv.mul_zero ht hK).next_order (h₁.add h₂ hK)
      (fun x hx => mul_germ (hv.1 x hx) (ht.1 x hx)) ?_
    filter_upwards [hv.2.1,ht.2.1] with n hn hn' x hx
    exact mul_germ (hn x hx) (hn' x hx)

theorem comp (hv : UpTo j v w H) (ht : UpTo j t u K) (hK : IsCompact K)
    (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    UpTo j (fun n x => v n (t n x)) (fun x => w (u x)) K := by
  induction j generalizing v w with
  | zero => exact hv.comp_zero ht hK hu hm
  | succ j ih =>
    have hh := ih hv.derivative (ht.mono (Nat.le_succ j))
    refine (hv.comp_zero ht hK hu hm).next_order (hh.mul ht.derivative hK)
      (fun x hx => comp_germ (hv.1 _ (hu hx)) (ht.1 x hx)) ?_
    filter_upwards [hv.2.1,ht.2.1,hm] with n hn hn' hmn x hx
    exact comp_germ (hn _ (hmn hx)) (hn' x hx)

end TetrationEnergy.Single.SmoothLimit.UpTo
