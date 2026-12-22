import TetrationEnergy.Single.Rate.Estimates.LeadingBound

/-! Consequences of the stability estimate. First apply it to the
polynomial competitor, whose tail vanishes. This gives a bound on
the leading coefficient that is independent of every other competitor. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology

variable {L κ T d u δ ν M : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}

section
variable (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
  (hs : Profile L T d X H S) (hν : 2 < ν) (hm : SmallMoments T d ν S)
  (stable : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
    gauge L T X S n v ≤ K * budget κ ν v)
include h hL hs hν hm stable

theorem leading_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, κ^n * |lead n L| ≤ C * decay ν n := by
  obtain ⟨B,hB,hb⟩ := leading h hL hs hν hm
  obtain ⟨K,hK,hk⟩ := stable
  refine ⟨K+B,add_pos hK hB,?_⟩
  filter_upwards [hk] with n hn
  have he := hn (polyData n L) ((glued_iff hL _).mpr (poly_fits n hL))
  have hp : budget κ ν (polyData n L) = decay ν n := by simp [budget,polyData]
  rw [hp] at he
  rw [add_mul]
  exact (hb n).trans (add_le_add_left he _)

theorem controlled_rate (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      ‖v.tail‖ ≤ M * |lead n L| → gauge L T X S n v ≤ C * decay ν n ∧
        κ^(n+1) * ‖v.tail‖ ≤ C * decay ν n := by
  obtain ⟨B,hB,hb⟩ := leading_rate h hL hs hν hm stable
  obtain ⟨K,hK,hk⟩ := stable
  have hκ : 0 < κ := zero_lt_one.trans h.radius
  let P := κ*M*B
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨max (K*(P+1)) P,lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [hb,hk] with n he hn v hv ht
  have hd : 0 ≤ decay ν n := by unfold decay; positivity
  have hp : κ^(n+1) * ‖v.tail‖ ≤ P * decay ν n := by
    calc
      _ ≤ κ^(n+1) * (M * |lead n L|) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = κ*M * (κ^n * |lead n L|) := by rw [pow_succ]; ring
      _ ≤ κ*M * (B * decay ν n) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = P * decay ν n := by rw [← mul_assoc]
  have hq : budget κ ν v ≤ (P+1)*decay ν n := by
    rw [budget,add_mul,one_mul]
    exact add_le_add_left hp _
  refine ⟨(hn v hv).trans ?_,hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)⟩
  apply (mul_le_mul_of_nonneg_left hq hK.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd

theorem density_rate (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      ‖v.density‖ ≤ M * |lead n L| → gauge L T X S n v ≤ C * decay ν n ∧
        κ^(n+1) * ‖v.tail‖ ≤ C * decay ν n := by
  obtain ⟨C,hC,hc⟩ := controlled_rate h hL hs hν hm stable hM
  exact ⟨C,hC,hc.mono fun _ hn v hv ht =>
    hn v hv ((tail_le_density ((glued_iff hL v).mp hv)).trans ht)⟩

theorem best_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      gauge L T X S n (best n L) ≤ C * decay ν n ∧
        κ^(n+1) * ‖(best n L).tail‖ ≤ C * decay ν n := by
  obtain ⟨C,hC,hc⟩ := density_rate h hL hs hν hm stable zero_le_one
  exact ⟨C,hC,hc.mono fun n hn => hn _ ((glued_iff hL _).mpr (best_fits n hL))
    (by rw [one_mul]; exact competitor_bound n hL)⟩

end
end TetrationEnergy.Single.Rate
