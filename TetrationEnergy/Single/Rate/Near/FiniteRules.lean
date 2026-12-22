import TetrationEnergy.Single.Rate.Near.FiniteRate

/-! The error exponent is unchanged under products and composition.
Only the limit needs an analytic neighborhood in the composition estimate. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.FiniteRate
open Set Filter Topology
variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j : ℕ}

theorem add (hv : FiniteRate s j v w K) (ht : FiniteRate s j t u K) :
    FiniteRate s j (fun n x => v n x + t n x) (fun x => w x + u x) K := by
  induction j generalizing v w t u with
  | zero =>
    exact zero hv.pos (hv.limit.add ht.limit) ((hv.regular.and ht.regular).mono fun _ hn x hx =>
      (hn.1 x hx).add (hn.2 x hx)) (hv.uniform.add ht.uniform)
  | succ j ih =>
    refine next (hv.limit.add ht.limit) ((hv.regular.and ht.regular).mono fun _ hn x hx =>
      (hn.1 x hx).add (hn.2 x hx)) (hv.uniform.add ht.uniform) (ih hv.derivative ht.derivative)
      (fun x hx => SmoothLimit.UpTo.add_germ (hv.limit x hx) (ht.limit x hx)) ?_
    filter_upwards [hv.regular,ht.regular] with n hn hn' x hx
    filter_upwards [(hn x hx).eventually (by simp),(hn' x hx).eventually (by simp)] with y hy hy'
    exact deriv_fun_add (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))

theorem mul (hv : FiniteRate s j v w K) (ht : FiniteRate s j t u K) (hK : IsCompact K) :
    FiniteRate s j (fun n x => v n x * t n x) (fun x => w x * u x) K := by
  induction j generalizing v w t u with
  | zero =>
    exact zero hv.pos (hv.limit.mul ht.limit) ((hv.regular.and ht.regular).mono fun _ hn x hx =>
      (hn.1 x hx).mul (hn.2 x hx)) (hv.uniform.mul ht.uniform hK
        hv.limit.continuousOn ht.limit.continuousOn (hv.uniform.tendsto hv.pos))
  | succ j ih =>
    have h₁ := ih hv.derivative (ht.mono (Nat.le_succ j))
    have h₂ := ih (hv.mono (Nat.le_succ j)) ht.derivative
    refine next (hv.limit.mul ht.limit) ((hv.regular.and ht.regular).mono fun _ hn x hx =>
      (hn.1 x hx).mul (hn.2 x hx)) (hv.uniform.mul ht.uniform hK
        hv.limit.continuousOn ht.limit.continuousOn (hv.uniform.tendsto hv.pos))
      (h₁.add h₂) (fun x hx => SmoothLimit.UpTo.mul_germ (hv.limit x hx) (ht.limit x hx)) ?_
    filter_upwards [hv.regular,ht.regular] with n hn hn' x hx
    filter_upwards [(hn x hx).eventually (by simp),(hn' x hx).eventually (by simp)] with y hy hy'
    exact deriv_fun_mul (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))

theorem comp (hv : FiniteRate s j v w H) (ht : FiniteRate s j t u K)
    (hK : IsCompact K) (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    FiniteRate s j (fun n x => v n (t n x)) (fun x => w (u x)) K := by
  induction j generalizing v w with
  | zero =>
    refine zero hv.pos (hv.limit.comp ht.limit hu) ?_
      (hv.uniform.comp ht.uniform hK hv.limit ht.limit.continuousOn hu hm (ht.uniform.tendsto ht.pos))
    filter_upwards [hv.regular,ht.regular,hm] with n hn hn' hmn x hx
    exact (hn _ (hmn hx)).comp x (hn' x hx)
  | succ j ih =>
    have hh := ih hv.derivative (ht.mono (Nat.le_succ j))
    refine next (hv.limit.comp ht.limit hu) ?_
      (hv.uniform.comp ht.uniform hK hv.limit ht.limit.continuousOn hu hm (ht.uniform.tendsto ht.pos))
      (hh.mul ht.derivative hK)
      (fun x hx => SmoothLimit.UpTo.comp_germ (hv.limit _ (hu hx)) (ht.limit x hx)) ?_
    · filter_upwards [hv.regular,ht.regular,hm] with n hn hn' hmn x hx
      exact (hn _ (hmn hx)).comp x (hn' x hx)
    filter_upwards [hv.regular,ht.regular,hm] with n hn hn' hmn x hx
    filter_upwards [(hn' x hx).continuousAt.eventually ((hn _ (hmn hx)).eventually (by simp)),
      (hn' x hx).eventually (by simp)] with y hy hy'
    exact ((hy.differentiableAt (by simp)).hasDerivAt.comp y
      (hy'.differentiableAt (by simp)).hasDerivAt).deriv

end TetrationEnergy.Single.Rate.FiniteRate
