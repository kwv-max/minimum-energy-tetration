import TetrationEnergy.Single.Above.Profile
import TetrationEnergy.Single.Above.Curvature
import TetrationEnergy.Single.Above.Smooth

/-! The free parameter is recoverable at the unique height of minimum derivative. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


open RealFixed
variable {b x L u v : ℝ} {W : ℝ → Data} {T U : ℝ → ℝ}

def first (T : ℝ → ℝ) := deriv (RealFixed.logSpeed T)
def second (T : ℝ → ℝ) := deriv (first T)

/-- The parameter is intrinsic to the function on the open height domain. -/
def Mark (T : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ b > (-2:ℝ), first T b = 0 ∧ 0 < first T (b+1) ∧
    second T b = (1+u)*first T (b+1)

theorem marks_unique (h : EqOn T U (Ioi (-2)))
    (hm : StrictMonoOn (first U) (Ioi (-2))) (ht : Mark T u) (hu : Mark U v) : u = v := by
  have he {t : ℝ} (hh : -2 < t) : first T =ᶠ[𝓝 t] first U := by
    have hf : T =ᶠ[𝓝 t] U := (lt_mem_nhds hh).mono fun _ hr => h hr
    exact (hf.deriv.fun_comp Real.log).deriv
  obtain ⟨a,ha,h₀,h₁,ha'⟩ := ht
  obtain ⟨b,hb,j₀,j₁,hb'⟩ := hu
  rw [(he ha).eq_of_nhds] at h₀
  have hab := hm.injOn (show a ∈ Ioi (-2) from ha) hb (h₀.trans j₀.symm)
  subst b
  have hd : second T a = second U a := (he ha).deriv.eq_of_nhds
  rw [hd,(he (show -2 < a+1 by linarith)).eq_of_nhds] at ha'
  exact add_left_cancel (mul_right_cancel₀ j₁.ne' (ha'.symm.trans hb'))

theorem Graph.increases (g : Graph L W) (hl : 0 < L) (c : Centered W b) :
    StrictMonoOn (first (trace W)) (Ioi (-2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t ht =>
    (g.log_deriv_two ht).continuousAt.continuousWithinAt)
  intro t ht
  have ht' : -2 < t := interior_subset ht
  rw [(g.log_deriv_two ht').deriv]
  exact g.curvature hl c ht'

theorem Graph.convex (g : Graph L W) (hl : 0 < L) (c : Centered W b) :
    StrictConvexOn ℝ (Ioi (-2:ℝ)) (RealFixed.logSpeed (trace W)) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun _ ht => (g.log_deriv ht).continuousAt.continuousWithinAt)
    ((g.increases hl c).mono interior_subset)

theorem marked {d : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hd : 0 < d) (g : Graph L W) (hb : -2 < b)
    (he : ∀ x ∈ Icc (0:ℝ) 1, W (b+x) = profile L u d x) :
    Centered W b ∧ Mark (trace W) u := by
  have h₀ := he 0 (by norm_num)
  rw [add_zero,profile_zero] at h₀
  have h₁ : (W (b+1)).slope = 2*d := by
    rw [he 1 (by norm_num)]
    simp [profile,slope,mul_comm]
  refine ⟨⟨hb,by rw [h₀],?_⟩,b,hb,?_⟩
  · intro x hx
    have hh := he (x-b) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [add_sub_cancel] at hh
    rw [hh]
    exact mul_pos hd (bend_pos hu _)
  · unfold second first
    rw [(g.log_deriv hb).deriv,(g.log_deriv (show -2 < b+1 by linarith)).deriv,
      (g.log_deriv_two hb).deriv,h₀,h₁]
    exact ⟨rfl,by positivity,by dsimp; ring⟩

end TetrationEnergy.Single.Above
