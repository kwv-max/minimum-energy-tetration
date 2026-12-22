import TetrationEnergy.Single.Above.Data

/-! Glue two smooth formulas when their value and three derivatives agree. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


variable {x : ℝ} {F U V : ℝ → Data}

theorem Regular.congr (hu : Regular U x) (he : F =ᶠ[𝓝 x] U) : Regular F x := by
  constructor
  · rw [he.eq_of_nhds]
    exact hu.pos
  · rw [he.eq_of_nhds]
    exact hu.value.congr_of_eventuallyEq (he.fun_comp Data.val)
  · rw [he.eq_of_nhds]
    exact hu.speed.congr_of_eventuallyEq (he.fun_comp Data.vel)
  · rw [he.eq_of_nhds]
    exact hu.slope.congr_of_eventuallyEq (he.fun_comp Data.slope)
  · exact hu.curve.congr (he.fun_comp Data.curve).symm

theorem Regular.join (hu : Regular U x) (hv : Regular V x)
    (hl : F =ᶠ[𝓝[≤] x] U) (hr : F =ᶠ[𝓝[≥] x] V) (he : F x = U x) (hf : F x = V x) :
    Regular F x := by
  have hn : Iic x ∪ Ici x ∈ 𝓝 x := by simp
  have hd (f g : Data → ℝ) (u : HasDerivAt (fun z => f (U z)) (g (U x)) x)
      (v : HasDerivAt (fun z => f (V z)) (g (V x)) x) :
      HasDerivAt (fun z => f (F z)) (g (F x)) x := by
    have h₁ := (u.hasDerivWithinAt (s:=Iic x)).congr_of_eventuallyEq
      (hl.fun_comp f) (congrArg f he)
    have h₂ := (v.hasDerivWithinAt (s:=Ici x)).congr_of_eventuallyEq
      (hr.fun_comp f) (congrArg f hf)
    rw [← he] at h₁
    rw [← hf] at h₂
    exact (h₁.union h₂).hasDerivAt hn
  refine ⟨he.symm ▸ hu.pos,hd Data.val Data.vel hu.value hv.value,
    hd Data.vel (fun j => j.vel*j.slope) hu.speed hv.speed,
    hd Data.slope Data.curve hu.slope hv.slope,?_⟩
  have h₁ := (hu.curve.continuousWithinAt (s:=Iic x)).congr_of_eventuallyEq
    (hl.fun_comp Data.curve) (congrArg Data.curve he)
  have h₂ := (hv.curve.continuousWithinAt (s:=Ici x)).congr_of_eventuallyEq
    (hr.fun_comp Data.curve) (congrArg Data.curve hf)
  exact (h₁.union h₂).continuousAt hn

end TetrationEnergy.Single.Above
