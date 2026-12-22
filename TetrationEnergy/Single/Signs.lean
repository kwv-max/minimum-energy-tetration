import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

noncomputable section
namespace TetrationEnergy.Single
open Polynomial Set

private lemma count_le {u v : ℝ → Prop} [DecidablePred u] [DecidablePred v]
    (S : Multiset ℝ) (h : ∀ x, u x → v x) :
    S.countP u ≤ S.countP v := by
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right S h)

private lemma count_lt {u v : ℝ → Prop} [DecidablePred u] [DecidablePred v]
    {S : Multiset ℝ} (h : ∀ x, u x → v x) {x : ℝ} (hx : x ∈ S)
    (ho : ¬u x) (hi : v x) : S.countP u < S.countP v := by
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.countP_cons_of_neg _ ho, Multiset.countP_cons_of_pos _ hi]
  exact Nat.lt_succ_of_le (count_le s h)

private lemma cross {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a ≠ 0) (hb : SignType.sign (p.eval b) = -SignType.sign (p.eval a)) :
    ∃ x ∈ Icc a b, p.eval x = 0 := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [sign_eq_neg_one_iff.mpr h, neg_neg] at hb
    exact intermediate_value_Icc hab p.continuous.continuousOn
      (show 0 ∈ Icc (p.eval a) (p.eval b) from ⟨h.le,(sign_eq_one_iff.mp hb).le⟩)
  · rw [sign_eq_one_iff.mpr h] at hb
    exact intermediate_value_Icc' hab p.continuous.continuousOn
      (show 0 ∈ Icc (p.eval b) (p.eval a) from ⟨(sign_eq_neg_one_iff.mp hb).le,h.le⟩)

private def before (p : ℝ[X]) (b : ℝ) :=
  p.roots.countP (fun x => 0 < x ∧ x ≤ b)

private theorem sample_count (p : ℝ[X]) (hp : p ≠ 0) (t : ℕ → ℝ)
    (hm : Monotone t) (ht : ∀ i, 0 ≤ t i) (q : ℝ[X])
    (hs : ∀ i ≤ q.natDegree, SignType.sign (p.eval (t i)) = SignType.sign (q.coeff i)) :
    q.signVariations ≤ before p (t q.natDegree) := by
  by_cases hq : q = 0
  · simp [hq]
  rw [signVariations_eq_eraseLead_add_ite hq]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero q with h | h
  · have ih := sample_count p hp t hm ht q.eraseLead (by
      intro i hi
      rw [eraseLead_coeff_of_ne _ (hi.trans_lt h).ne]
      exact hs i (hi.trans h.le))
    have hsub : ∀ x : ℝ, (0 < x ∧ x ≤ t q.eraseLead.natDegree) →
        (0 < x ∧ x ≤ t q.natDegree) := fun _ hx => ⟨hx.1,hx.2.trans (hm h.le)⟩
    split
    next he =>
      have ha := hs q.eraseLead.natDegree h.le
      rw [← eraseLead_coeff_of_ne _ h.ne, coeff_natDegree] at ha
      have hb := hs q.natDegree le_rfl
      rw [coeff_natDegree] at hb
      have hn : p.eval (t q.eraseLead.natDegree) ≠ 0 := by
        intro hz
        rw [hz, sign_zero] at ha
        rw [← ha, neg_zero] at he
        exact hq (leadingCoeff_eq_zero.mp (sign_eq_zero_iff.mp he))
      obtain ⟨x,hx,hz⟩ := cross (hm h.le) hn (hb.trans (he.trans (congrArg Neg.neg ha.symm)))
      have hlt := lt_of_le_of_ne hx.1 (by intro h'; exact hn (h'.symm ▸ hz))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (count_lt hsub ((mem_roots hp).mpr hz)
        (fun hu => hlt.not_ge hu.2) ⟨lt_of_le_of_lt (ht _) hlt,hx.2⟩))
    next => exact (Nat.add_zero _).le.trans (ih.trans (count_le _ hsub))
  · have hn : SignType.sign q.leadingCoeff ≠ 0 :=
      fun h' => hq (leadingCoeff_eq_zero.mp (sign_eq_zero_iff.mp h'))
    simp [h,hn]
termination_by q.natDegree

theorem no_extra_root (p : ℝ[X]) (t : ℕ → ℝ) (hm : Monotone t)
    (ht : ∀ i, 0 ≤ t i)
    (hs : ∀ i ≤ p.natDegree, SignType.sign (p.eval (t i)) = SignType.sign (p.coeff i))
    {r : ℝ} (hr : t p.natDegree ≤ r) (hz : p.eval r = 0) : p = 0 := by
  by_contra hp
  have hlt : t p.natDegree < r := by
    apply lt_of_le_of_ne hr
    intro he
    have hh := hs p.natDegree le_rfl
    rw [he,hz,sign_zero,coeff_natDegree] at hh
    exact hp (leadingCoeff_eq_zero.mp (sign_eq_zero_iff.mp hh.symm))
  have h := (roots_countP_pos_le_signVariations p).trans (sample_count p hp t hm ht p hs)
  exact (not_lt.mpr h) (count_lt (fun _ hh => hh.1) ((mem_roots hp).mpr hz)
    (fun hu => hlt.not_ge hu.2) ((ht _).trans_lt hlt))

end TetrationEnergy.Single
