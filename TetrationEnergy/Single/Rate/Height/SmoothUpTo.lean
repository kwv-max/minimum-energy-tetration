import TetrationEnergy.Single.Rate.Height.SmoothRate

/-! An estimate for the derivative on a neighborhood gives the next order. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.SmoothRate
open Set Filter Topology

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j k : ℕ}

namespace UpTo

theorem mono (h : UpTo s j v w K) (hk : k ≤ j) : UpTo s k v w K :=
  ⟨h.1.mono hk,fun m hm => h.2 m (hm.trans hk)⟩

theorem uniform (h : UpTo s j v w K) : UniformRate s v w K := by
  simpa only [iteratedDeriv_zero] using h.2 0 (Nat.zero_le j)

theorem zero (h : SmoothLimit.UpTo 0 v w K) (hu : UniformRate s v w K) :
    UpTo s 0 v w K := by
  refine ⟨h,fun k hk => ?_⟩
  simpa only [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero] using hu

theorem derivative (h : UpTo s (j+1) v w K) :
    UpTo s j (fun n => deriv (v n)) (deriv w) K := by
  refine ⟨h.1.derivative,fun k hk => ?_⟩
  simpa only [iteratedDeriv_succ'] using h.2 (k+1) (Nat.succ_le_succ hk)

theorem next_order (ht : UpTo s 0 t u K) (hv : UpTo s j v w K)
    (he : ∀ x ∈ K, deriv u =ᶠ[𝓝 x] w)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ K, deriv (t n) =ᶠ[𝓝 x] v n) :
    UpTo s (j+1) t u K := by
  refine ⟨ht.1.next_order hv.1 he hf,?_⟩
  rintro (_|m) hm
  · exact ht.2 0 le_rfl
  simp only [iteratedDeriv_succ']
  exact (hv.2 m (Nat.le_of_succ_le_succ hm)).congr
    (fun x hx => ((he x hx).iteratedDeriv_eq m).symm)
    (hf.mono fun _ hn x hx => ((hn x hx).iteratedDeriv_eq m).symm)

end UpTo

theorem scalars {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d))
    (hb : ∃ C > (0:ℝ), ∀ᶠ n in atTop, |c n - d| ≤ C * decay s n) :
    SmoothRate s (fun n _ => c n) (fun _ => d) K := by
  refine ⟨SmoothLimit.scalars hc,?_⟩
  rintro (_|m)
  · obtain ⟨C,hC,hb⟩ := hb
    simp only [iteratedDeriv_zero]
    exact ⟨C,hC,hb.mono fun _ hn _ _ => hn⟩
  refine ⟨1,one_pos,Eventually.of_forall fun n x _ => ?_⟩
  simp only [iteratedDeriv_const, Nat.succ_ne_zero, if_false, sub_self, abs_zero, decay]
  positivity

end TetrationEnergy.Single.Rate.SmoothRate
