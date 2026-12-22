import TetrationEnergy.Single.Slit.LocalForm
import TetrationEnergy.Single.Slit.Allowed

/-! Holomorphic complex tetration on the slit plane. The proof uses
actual inverse functions of the Abel maps, including at a seam. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


theorem invert_germ {f g V : ℂ → ℂ} (ha : AnalyticAt ℂ f x)
    (hd : deriv f x ≠ 0) (hg : AnalyticAt ℂ g x) (hn : deriv g x ≠ 0)
    (he : V ∘ f =ᶠ[𝓝 x] g) : AnalyticAt ℂ V (f x) ∧ deriv V (f x) ≠ 0 := by
  let u := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hu : AnalyticAt ℂ u (f x) := ha.analyticAt_localInverse hd
  have h₀ : u (f x) = x := HasStrictFDerivAt.localInverse_apply_image ..
  have h₁ : ∀ᶠ z in 𝓝 (f x), f (u z) = z := ha.hasStrictDerivAt.eventually_right_inverse hd
  have h₂ : Tendsto u (𝓝 (f x)) (𝓝 x) := by simpa only [h₀] using hu.continuousAt.tendsto
  have h₃ : AnalyticAt ℂ V (f x) := by
    have hh : AnalyticAt ℂ g (u (f x)) := h₀.symm ▸ hg
    apply (hh.comp hu).congr
    filter_upwards [h₁,h₂.eventually he] with w hw he'
    exact he'.symm.trans (congrArg V hw)
  refine ⟨h₃,fun h => hn ?_⟩
  rw [← he.deriv_eq,deriv_comp x h₃.differentiableAt ha.differentiableAt,h,zero_mul]

theorem tower_regular (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    (hz : z ∈ domain) : AnalyticAt ℂ (tower L A) z ∧ deriv (tower L A) z ≠ 0 := by
  obtain ⟨x,n,hr⟩ := represents_exists q z
  have h := certificate_of_base hl
  have hx := half_fundamental h hr.1
  have hc := hr.allowed q hl hz
  have ha : AnalyticAt ℂ (fun y => A y + n) x := (q.analytic _ hx).add analyticAt_const
  have hd : deriv (fun y => A y + n) x ≠ 0 := by
    rw [deriv_add_const]; exact q.deriv_ne_zero h hx
  rw [hr.2]
  exact invert_germ (f := fun y => A y+n) (x := x) ha hd (iterate_analytic h hc) (iterate_deriv_ne_zero h hc)
    (translate_germ q h hr.1 n)

theorem tower_step (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    (hz : z ∈ domain) : tower L A (z+1) = exp ((L:ℂ)*tower L A z) := by
  obtain ⟨x,n,hr⟩ := represents_exists q z
  have hr' : Represents L A (z+1) x (n+1) :=
    ⟨hr.1,by rw [hr.2,Int.cast_add,Int.cast_one,add_assoc]⟩
  rw [hr'.value q,hr.value q]
  exact iterate_succ (certificate_of_base hl) (hr.allowed q hl hz)

theorem tower_reflect (q : IsKneserAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    (hz : z ∈ domain) : tower L A (conj z) = conj (tower L A z) := by
  obtain ⟨x,n,hr⟩ := represents_exists q z
  have h := certificate_of_base hl
  rw [(hr.reflect q h).value q,hr.value q]
  exact iterate_conj h (hr.allowed q hl hz)

end TetrationEnergy.Single.Slit
