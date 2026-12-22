import TetrationEnergy.Single.Certificates.CertTile

/-! Assembling consecutive verified mesh points into interval panels. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set

variable {L r A : ℝ} {l : Pairs} {m : Params} {k : ℕ}

theorem tile_panel (h : Fit L l r A) (hm : m.Valid L l) (hs : Moments l)
    {b : Tile} (hk : k < 64) (hv : b.check m l k = true) :
    Panel (E L l) ((k:ℝ)/4) (((k:ℝ)+1)/4) (micro b.cost/4) := by
  rw [Tile.check,Bool.and_eq_true] at hv
  have ht := Tile.safe hv.1
  let P := residualThird h.certificate l
  have he (i : ℕ) (hi : i ≤ b.steps) : ‖E L l (b.time k i)‖ ≤ micro b.value ∧
      ‖P.d (b.time k i)‖ ≤ micro b.slope := by
    rw [← P.first_eq]
    exact Tile.node_ok h.certificate hm ht.pos hk hi (Tile.rows_node hv.2 hi)
  have localPanel (i : ℕ) (hi : i < b.steps) :
      Panel (E L l) (b.time k i) (b.time k (i+1))
        ((b.time k (i+1)-b.time k i)*micro b.cost) := by
    have hnon : 0 ≤ 6.25*weight ((k:ℝ)/4) := mul_nonneg (by norm_num) (weight_pos _).le
    refine panel_between P (b.mono k (Nat.le_succ _)) hnon ?_ (he i hi.le)
      (he (i+1) hi) ?_ ?_ ht.cap
    · intro x hx
      have hb : (k:ℝ)/4 ≤ x := by
        rw [← Tile.start ht.pos]
        exact (b.mono k (Nat.zero_le i)).trans hx.1
      exact (residual_rate h hs ((by positivity : 0 ≤ (k:ℝ)/4).trans hb)).trans
        (mul_le_mul_of_nonneg_left (weight_anti hb) (by norm_num))
    · rw [Tile.width]
      exact (add_le_add_right ht.rise _).trans_lt ht.slope
    · rw [Tile.width]
      apply le_trans _ ht.total
      gcongr
      exact ht.rise
  have partialPanel (n : ℕ) (hn : 0 < n) (hn' : n ≤ b.steps) :
      Panel (E L l) (b.time k 0) (b.time k n) ((b.time k n-b.time k 0)*micro b.cost) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases n.eq_zero_or_pos with rfl|hp
      · exact localPanel 0 hn'
      have ha := (ih hp (by omega)).append h.E_diff.continuous (localPanel n hn')
      rwa [show (b.time k n-b.time k 0)*micro b.cost +
        (b.time k (n+1)-b.time k n)*micro b.cost =
        (b.time k (n+1)-b.time k 0)*micro b.cost by ring] at ha
  have hu := partialPanel b.steps ht.pos le_rfl
  rw [Tile.start ht.pos,Tile.finish ht.pos,
    show (((k:ℝ)+1)/4-(k:ℝ)/4)*micro b.cost = micro b.cost/4 by ring] at hu
  exact hu

theorem list_panel (h : Fit L l r A) (hm : m.Valid L l) (hs : Moments l)
    {bs : List Tile} (hp : bs ≠ []) (hk : k+bs.length ≤ 64) (hv : checkList m l k bs = true) :
    Panel (E L l) ((k:ℝ)/4) (((k:ℝ)+bs.length)/4) (micro (costs bs)/4) := by
  induction bs generalizing k with
  | nil => exact False.elim (hp rfl)
  | cons b bs ih =>
    rw [checkList,Bool.and_eq_true] at hv
    rw [List.length_cons] at hk
    have hl := tile_panel h hm hs (show k < 64 by omega) hv.1
    by_cases hb : bs = []
    · subst bs
      simpa [costs] using hl
    have hr := ih (k := k+1) hb (by omega) hv.2
    rw [Nat.cast_add,Nat.cast_one] at hr
    have hu := hl.append h.E_diff.continuous hr
    rw [List.length_cons,costs]
    unfold micro at hu ⊢
    push_cast
    rwa [show (k:ℝ)+1+bs.length = (k:ℝ)+(bs.length+1) by ring,
      show ((b.cost:ℝ)/1000000)/4+((costs bs:ℝ)/1000000)/4 =
        (((b.cost:ℝ)+costs bs)/1000000)/4 by ring] at hu

end TetrationEnergy.Single.Fixed.Cert

