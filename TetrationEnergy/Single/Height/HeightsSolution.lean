import TetrationEnergy.Single.Height.HeightsBase
import Mathlib.Order.Monotone.Union

/-! The normalized inverse gives a continuous, strictly increasing solution
of the iteration equation. The equation and the prescribed base interval
determine the extension uniquely. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

/-- Normalized real inverse on one closed height interval. -/
structure HeightSeed (t : ℝ → ℝ) : Prop where
  cont : ContinuousOn t (Icc (-1) 0)
  strict : StrictMonoOn t (Icc (-1) 0)
  neg_one : t (-1) = 0
  zero : t 0 = 1

/-- Real iteration and normalization on the full height domain. -/
structure HeightSolution (L : ℝ) (T : ℝ → ℝ) : Prop where
  cont : ContinuousOn T (Ioi (-2))
  strict : StrictMonoOn T (Ioi (-2))
  neg_one : T (-1) = 0
  zero : T 0 = 1
  one : T 1 = Real.exp L
  step : ∀ x : ℝ, -2 < x → T (x+1) = Real.exp (L * T x)

variable {t T : ℝ → ℝ} {L : ℝ}

theorem heightExtension_unique (hL : 0 < L) (hb : EqOn T t (Icc (-1) 0))
    (hs : ∀ x : ℝ, -2 < x → T (x+1) = Real.exp (L * T x)) :
    EqOn T (heightExtension L t) (Ioi (-2)) := by
  have hi (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 0) (n : ℕ) :
      T (u + n) = (fun y : ℝ => Real.exp (L*y))^[n] (t u) := by
    induction n with
    | zero => simpa using hb hu
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,hs _ (by linarith [hu.1,Nat.cast_nonneg (α := ℝ) n]),
        ih,Function.iterate_succ_apply']
  intro x hx
  change -2 < x at hx
  by_cases h : x < -1
  · have hm : x + 1 ∈ Icc (-1:ℝ) 0 := ⟨by linarith,by linarith⟩
    rw [heightExtension,if_pos h,← hb hm,hs x hx,Real.log_exp,mul_div_cancel_left₀ _ hL.ne']
  · have hy := height_cell (not_lt.mp h)
    have hm : x - (⌈x⌉₊:ℝ) ∈ Icc (-1:ℝ) 0 := ⟨by linarith only [hy.1],sub_nonpos.mpr hy.2⟩
    rw [heightExtension,if_neg h,← hi _ hm,sub_add_cancel]

namespace HeightSeed

theorem pos (h : HeightSeed t) (x : ℝ) (hx : x ∈ Ioc (-1:ℝ) 0) : 0 < t x :=
  h.neg_one.symm.trans_lt (h.strict (by norm_num : (-1:ℝ) ∈ Icc (-1) 0)
    (Ioc_subset_Icc_self hx) hx.1)

theorem congr (h : HeightSeed t) (he : EqOn t T (Icc (-1) 0)) : HeightSeed T := by
  refine ⟨h.cont.congr he.symm,?_,(he (by norm_num : (-1:ℝ) ∈ Icc (-1) 0)).symm.trans h.neg_one,
    (he (by norm_num : (0:ℝ) ∈ Icc (-1) 0)).symm.trans h.zero⟩
  intro x hx y hy hxy
  rw [← he hx,← he hy]
  exact h.strict hx hy hxy

theorem of_speed {a b : ℝ} {v : ℝ → ℝ} (hv : Speed a b v) :
    HeightSeed (recoveredInverse v) := by
  have hi := Recover.inverse hv
  have he := Recover.abel_ends hv
  refine ⟨Recover.inverse_continuous hv,?_,?_,?_⟩
  · intro x hx y hy hxy
    by_contra! hn
    have hh := (Recover.abel_mono hv).monotoneOn ((Recover.inverse_bijective hv).mapsTo hy)
      ((Recover.inverse_bijective hv).mapsTo hx) hn
    rw [hi.2 hy,hi.2 hx] at hh
    exact hxy.not_ge hh
  · simpa only [he.1] using hi.1 (left_mem_Icc.mpr zero_le_one)
  · simpa only [he.2] using hi.1 (right_mem_Icc.mpr zero_le_one)

private theorem join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : ContinuousOn T (Icc a b) ∧ StrictMonoOn T (Icc a b))
    (h' : ContinuousOn T (Icc b c) ∧ StrictMonoOn T (Icc b c)) :
    ContinuousOn T (Icc a c) ∧ StrictMonoOn T (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact ⟨h.1.union_of_isClosed h'.1 isClosed_Icc isClosed_Icc,
    h.2.union h'.2 (isGreatest_Icc hab) (isLeast_Icc hbc)⟩

private theorem backward (h : HeightSeed t) (hL : 0 < L)
    {a : ℝ} (ha : a ∈ Ioc (-2:ℝ) (-1)) :
    ContinuousOn (heightExtension L t) (Icc a (-1)) ∧
    StrictMonoOn (heightExtension L t) (Icc a (-1)) := by
  have hsub : Icc a (-1) ⊆ Ioc (-2:ℝ) (-1) := fun _ hx => ⟨ha.1.trans_le hx.1,hx.2⟩
  have hm (x : ℝ) (hx : x ∈ Icc a (-1)) : x + 1 ∈ Ioc (-1:ℝ) 0 :=
    ⟨by linarith only [(hsub hx).1],by linarith only [hx.2]⟩
  have hc : ContinuousOn (fun x => t (x+1)) (Icc a (-1)) :=
    h.cont.comp (f := fun x => x+1) (by fun_prop) (fun x hx => Ioc_subset_Icc_self (hm x hx))
  refine ⟨((hc.log (fun x hx => (h.pos _ (hm x hx)).ne')).div_const L).congr
    (fun _ hx => heightExtension_backward L h.neg_one h.zero (hsub hx)),?_⟩
  intro x hx y hy hxy
  rw [heightExtension_backward L h.neg_one h.zero (hsub hx),
    heightExtension_backward L h.neg_one h.zero (hsub hy)]
  exact (div_lt_div_iff_of_pos_right hL).mpr (Real.log_lt_log (h.pos _ (hm x hx))
    (h.strict (Ioc_subset_Icc_self (hm _ hx)) (Ioc_subset_Icc_self (hm _ hy))
      (by linarith only [hxy])))

private theorem forward (h : HeightSeed t) (hL : 0 < L) (n : ℕ) :
    ContinuousOn (heightExtension L t) (Icc ((n:ℝ)-1) n) ∧
    StrictMonoOn (heightExtension L t) (Icc ((n:ℝ)-1) n) := by
  let g := fun x : ℝ => Real.exp (L*x)
  have hd : Continuous g := by unfold g; fun_prop
  have hg : StrictMono g := fun _ _ hxy => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hL)
  have hm : MapsTo (fun x : ℝ => x-n) (Icc ((n:ℝ)-1) n) (Icc (-1) 0) :=
    fun _ hx => ⟨by linarith only [hx.1],sub_nonpos.mpr hx.2⟩
  have hc : ContinuousOn (fun x : ℝ => t (x-n)) (Icc ((n:ℝ)-1) n) :=
    h.cont.comp (by fun_prop) hm
  refine ⟨((hd.iterate n).comp_continuousOn hc).congr
    (fun _ hx => heightExtension_forward L h.neg_one h.zero n hx),?_⟩
  intro x hx y hy hxy
  rw [heightExtension_forward L h.neg_one h.zero n hx,heightExtension_forward L h.neg_one h.zero n hy]
  exact hg.iterate n (h.strict (hm hx) (hm hy) (sub_lt_sub_right hxy _))

private theorem bounded (h : HeightSeed t) (hL : 0 < L)
    {a : ℝ} (ha : a ∈ Ioc (-2:ℝ) (-1)) (n : ℕ) :
    ContinuousOn (heightExtension L t) (Icc a n) ∧ StrictMonoOn (heightExtension L t) (Icc a n) := by
  induction n with
  | zero =>
    have h₀ := h.forward hL 0
    rw [Nat.cast_zero,zero_sub] at h₀
    rw [Nat.cast_zero]
    exact join ha.2 (by norm_num) (h.backward hL ha) h₀
  | succ n ih =>
    have h₁ := h.forward hL (n+1)
    rw [Nat.cast_succ,add_sub_cancel_right] at h₁
    rw [Nat.cast_succ]
    exact join (by linarith [ha.2,Nat.cast_nonneg (α := ℝ) n]) (by linarith) ih h₁

theorem solution (h : HeightSeed t) (hL : 0 < L) : HeightSolution L (heightExtension L t) := by
  obtain ⟨hm,hz,h₁⟩ := heightExtension_ends L h.neg_one h.zero
  refine ⟨?_,?_,hm,hz,h₁,fun _ hx => heightExtension_step hL h.neg_one h.zero h.pos hx⟩
  · intro x hx
    obtain ⟨a,ha,hax⟩ := exists_between (lt_min (show -2 < x from hx)
      (by norm_num : (-2:ℝ) < -1))
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ((h.bounded hL ⟨ha,(lt_min_iff.mp hax).2.le⟩ n).1.continuousAt
      (Icc_mem_nhds (lt_min_iff.mp hax).1 hn)).continuousWithinAt
  · intro x hx y _ hxy
    obtain ⟨n,hn⟩ := exists_nat_gt y
    have ha : min x (-1) ∈ Ioc (-2:ℝ) (-1) :=
      ⟨lt_min hx (by norm_num),min_le_right _ _⟩
    exact (h.bounded hL ha n).2 ⟨min_le_left _ _,(hxy.trans hn).le⟩
      ⟨(min_le_left _ _).trans hxy.le,hn.le⟩ hxy

end HeightSeed

end TetrationEnergy.Single

