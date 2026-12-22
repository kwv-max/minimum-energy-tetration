import TetrationEnergy.Single.Orbit.OrbitDomain
import TetrationEnergy.Single.Warp.WarpCore

/-! Forward trajectories are allowed to leave the two log charts.
A sloping lower bound gives an open set on which the first nonnegative
iterate is well-defined. Injectivity lets us cancel any common last steps. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed
open scoped Real ComplexConjugate

variable {L : ℝ} {x y z w : ℂ}

/-- The branch below the landing strip. -/
def basin (L : ℝ) : Set ℂ :=
  {z | z.im < θ L ∧ (-2.43 < z.im ∨ -2.43 - 0.13 * (|z.re| - 5) < z.im)}

def half (L : ℝ) : Set ℂ := {z | z.im ∈ Ico 0 (θ L)}
abbrev core (L : ℝ) := Warp.closedFlat 0 (θ L)

theorem basin_open (L : ℝ) : IsOpen (basin L) :=
  (isOpen_lt continuous_im continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).union (isOpen_lt (by fun_prop) continuous_im))

theorem half_basin (L : ℝ) : half L ⊆ basin L :=
  fun _ hz => ⟨hz.2,Or.inl (lt_of_lt_of_le (by norm_num) hz.1)⟩

theorem half_core (L : ℝ) : half L ⊆ core L := fun _ hz => ⟨hz.1,hz.2.le⟩

theorem core_zone (h : Certificate L) : core L ⊆ zone := by
  intro z hz
  left
  rw [abs_of_nonneg hz.1]
  linarith only [hz.2,h.theta.2]

theorem basin_zone (h : Certificate L) : basin L ⊆ zone := by
  intro z hz
  rcases hz with ⟨hu,hl|hl⟩
  · exact Or.inl (abs_lt.mpr ⟨hl,by linarith only [hu,h.theta.2]⟩)
  · by_cases hr : 4.4 < |z.re|
    · exact Or.inr hr
    exact Or.inl (abs_lt.mpr ⟨by linarith,by linarith only [hu,h.theta.2]⟩)

theorem basin_next (h : Certificate L) (hz : z ∈ basin L) (hi : z.im < 0) :
    advance L z ∈ basin L := by
  have hm := basin_zone h hz
  have hr := advance_rise h hm hi.le
  refine ⟨advance_below h hm hi,?_⟩
  rcases hz.2 with hs|ht
  · exact Or.inl (by linarith only [hs,hr])
  · have hv := norm_sub_norm_le z.re (advance L z).re
    simp only [Real.norm_eq_abs] at hv
    rw [abs_sub_comm] at hv
    exact Or.inr (by linarith only [ht,hv,hr,real_change h hm])

theorem basin_reflect (hz : z ∈ basin L) : -conj z ∈ basin L := by simpa [basin] using hz
theorem half_reflect (hz : z ∈ half L) : -conj z ∈ half L := by simpa [half] using hz

/-- A finite sequence of steps made strictly below height zero. -/
inductive Route (L : ℝ) : ℂ → ℂ → Prop
  | refl (z : ℂ) : Route L z z
  | step {z w : ℂ} (hz : z ∈ basin L) (hi : z.im < 0)
      (next : Route L (advance L z) w) : Route L z w

namespace Route

theorem last (p : Route L x z) :
    x = z ∨ ∃ v, Route L x v ∧ v ∈ basin L ∧ v.im < 0 ∧ advance L v = z := by
  induction p with
  | refl => exact Or.inl rfl
  | @step u w hu hi _ ih =>
    right
    rcases ih with rfl|⟨v,hv,hm,hn,he⟩
    · exact ⟨u,.refl _,hu,hi,rfl⟩
    · exact ⟨v,.step hu hi hv,hm,hn,he⟩

theorem comparable (h : Certificate L) (p : Route L x z) (q : Route L y z) :
    Route L x y ∨ Route L y x := by
  induction p with
  | refl => exact Or.inr q
  | @step u w hu hi _ ih =>
    rcases ih q with ha|hb
    · exact Or.inl (.step hu hi ha)
    rcases hb.last with rfl|⟨v,hv,hm,_,he⟩
    · exact Or.inl (.step hu hi (.refl _))
    · have he' := advance_injective h (basin_zone h hm) (basin_zone h hu) he
      exact Or.inr (he' ▸ hv)

theorem unique (p : Route L x z) (q : Route L x w) (hz : z ∈ half L) (hw : w ∈ half L) :
    z = w := by
  induction p with
  | refl =>
    cases q with
    | refl => rfl
    | step _ hn => exact (hn.not_ge hz.1).elim
  | step _ hn _ ih =>
    cases q with
    | refl => exact (hn.not_ge hw.1).elim
    | step _ _ q' => exact ih q' hz

theorem reflect (h : Certificate L) (p : Route L x z) : Route L (-conj x) (-conj z) := by
  induction p with
  | refl => exact .refl _
  | step hu hi _ ih =>
    refine .step (basin_reflect hu) (by simpa using hi) ?_
    rwa [advance_reflect h (basin_zone h hu)]

end Route

theorem landing_exists (h : Certificate L) (hz : z ∈ basin L) : ∃ w ∈ half L, Route L z w := by
  have aux (n : ℕ) (x : ℂ) (hx : x ∈ basin L) (hn : 0 ≤ x.im + 0.69 * n) :
      ∃ w ∈ half L, Route L x w := by
    induction n generalizing x with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero] at hn
      exact ⟨x,⟨hn,hx.1⟩,.refl _⟩
    | succ n ih =>
      rcases le_or_gt 0 x.im with hp|hi
      · exact ⟨x,⟨hp,hx.1⟩,.refl _⟩
      rw [Nat.cast_succ] at hn
      obtain ⟨w,hw,hh⟩ := ih (advance L x) (basin_next h hx hi)
        (by linarith only [hn,advance_rise h (basin_zone h hx) hi.le])
      exact ⟨w,hw,.step hx hi hh⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (-z.im/0.69)
  rw [div_lt_iff₀ (by norm_num)] at hn
  exact aux n z hz (by linarith only [hn])

def landing (L : ℝ) (z : ℂ) : ℂ := Classical.epsilon fun w => w ∈ half L ∧ Route L z w

theorem landing_spec (h : Certificate L) (hz : z ∈ basin L) :
    landing L z ∈ half L ∧ Route L z (landing L z) :=
  Classical.epsilon_spec (landing_exists h hz)

theorem landing_eq (h : Certificate L) (hz : z ∈ basin L)
    (hw : w ∈ half L) (p : Route L z w) : landing L z = w :=
  (landing_spec h hz).2.unique p (landing_spec h hz).1 hw

theorem landing_self (h : Certificate L) (hz : z ∈ half L) : landing L z = z :=
  landing_eq h (half_basin L hz) hz (.refl _)

theorem landing_next (h : Certificate L) (hz : z ∈ basin L) (hi : z.im < 0) :
    landing L z = landing L (advance L z) := by
  obtain ⟨hw,pp⟩ := landing_spec h (basin_next h hz hi)
  exact landing_eq h hz hw (.step hz hi pp)

theorem landing_reflect (h : Certificate L) (hz : z ∈ basin L) :
    landing L (-conj z) = -conj (landing L z) := by
  obtain ⟨hw,pp⟩ := landing_spec h hz
  exact landing_eq h (basin_reflect hz) (half_reflect hw) (pp.reflect h)

end TetrationEnergy.Single.Orbit
