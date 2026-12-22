import TetrationEnergy.Single.Orbit.OrbitSinc

/-! Ascent and injectivity of the seam step in the full horizontal strip
and two half planes. The larger ends can have arbitrarily negative height. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Fixed.Gluing
open scoped Real ComplexConjugate

variable {L : ℝ} {z w : ℂ}

def zone : Set ℂ := {z | |z.im| < 2.43 ∨ 4.4 < |z.re|}

def advance (L : ℝ) (z : ℂ) := G L z + (θ L:ℂ)*I

@[simp] theorem advance_re (L : ℝ) (z : ℂ) : (advance L z).re = (G L z).re := by
  simp [advance]

@[simp] theorem advance_im (L : ℝ) (z : ℂ) : (advance L z).im = (G L z).im + θ L := by
  simp [advance]

theorem zone_open : IsOpen zone :=
  (isOpen_lt continuous_im.abs continuous_const).union (isOpen_lt continuous_const continuous_re.abs)

theorem zone_chart (hz : z ∈ zone) : Chart z := by
  rcases hz with hs|ht
  · exact strip_chart hs.le
  · exact end_chart (by linarith)

theorem zone_reflect (hz : z ∈ zone) : -conj z ∈ zone := by simpa [zone] using hz

theorem end_convex_bound (h : Certificate L) {S : Set ℂ} (hc : Convex ℝ S)
    (hs : ∀ z ∈ S, 3 ≤ |z.re|) (hz : z ∈ S) (hw : w ∈ S) :
    ‖(G L z - z) - (G L w - w)‖ ≤ 0.1 * ‖z-w‖ := by
  refine hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => G L z - z)
    (f' := fun v => deriv (G L) v - 1) ?_ ?_ hw hz
  · intro u hu
    have hd := (h.G_analytic (end_chart (hs u hu))).differentiableAt
    exact (hd.hasDerivAt.sub (hasDerivAt_id' u)).hasDerivWithinAt
  · intro u hu
    linarith only [(h.G_ends (hs u hu)).2,exp_end (hs u hu)]

theorem end_vertical_bound (h : Certificate L) (hz : 3 ≤ |z.re|) (hw : z.re = w.re) :
    ‖(G L z - z) - (G L w - w)‖ ≤ 0.1 * ‖z-w‖ := by
  rcases le_total 0 z.re with hp|hn
  · rw [abs_of_nonneg hp] at hz
    exact end_convex_bound h (convex_halfSpace_re_ge 3)
      (fun u hu => le_trans hu (le_abs_self _)) hz (show 3 ≤ w.re by rwa [← hw])
  · rw [abs_of_nonpos hn] at hz
    have ht : z.re ≤ -3 := by linarith
    exact end_convex_bound h (convex_halfSpace_re_le (-3))
      (fun u hu => by change u.re ≤ -3 at hu; linarith [neg_le_abs u.re]) ht
      (show w.re ≤ -3 by rwa [← hw])

theorem end_im (h : Certificate L) (hz : 3 ≤ |z.re|) :
    |(G L z).im - z.im| < 0.1 := by
  have hi := (abs_im_le_norm _).trans_lt (h.G_ends hz).1
  rw [add_im,ofReal_im,add_zero,sub_im] at hi
  linarith only [hi,exp_end hz]

theorem real_change (h : Certificate L) (hz : z ∈ zone) :
    |(advance L z).re - z.re| < 0.7 := by
  rw [advance_re,← sub_re]
  rcases hz with hs|ht
  · exact (h.G_wide hs.le).2.2
  · exact (abs_re_le_norm _).trans_lt
      ((h.G_end_bounds (z := z) (by linarith)).1.trans (by norm_num))

theorem advance_deriv (h : Certificate L) (hz : z ∈ zone) :
    HasStrictDerivAt (advance L) (deriv (G L) z) z :=
  (h.G_analytic (zone_chart hz)).hasStrictDerivAt.add_const _

theorem advance_ne (h : Certificate L) (hz : z ∈ zone) :
    deriv (advance L) z ≠ 0 := by
  rw [(advance_deriv h hz).hasDerivAt.deriv]
  exact h.G_deriv_ne (zone_chart hz)

theorem advance_reflect (h : Certificate L) (hz : z ∈ zone) :
    advance L (-conj z) = -conj (advance L z) := by
  have hc := zone_chart hz
  have hx : X L (conj z) = conj (X L z) := by simp [X,Pq,exp_conj]
  have hy : Yc L (conj z) = conj (Yc L z) := by simp [Yc,Qq,exp_conj]
  have hg : G L (conj z) = conj (G L z) := by
    rw [G,G,hx,hy,log_sinc_conj (h.X_ne hc) (h.X_norm hc),
      log_sinc_conj (h.Yc_ne hc) (h.Yc_norm hc),map_sub,map_add]
  rw [advance,advance,G_odd,hg]
  simp
  ring

theorem advance_real (h : Certificate L) (t : ℝ) :
    advance L t = (g L t:ℂ) + (θ L:ℂ)*I := by rw [advance,h.G_real]

theorem advance_above (h : Certificate L) (hz : z ∈ zone) (hi : 0 ≤ z.im) :
    θ L ≤ (advance L z).im := by
  rw [advance_im,le_add_iff_nonneg_left]
  rcases hi.eq_or_lt with he|hp
  · have hz₀ : z = (z.re:ℂ) := by apply Complex.ext <;> simp [← he]
    rw [hz₀,h.G_real,ofReal_im]
  by_cases hs : |z.im| ≤ 2.43
  · exact (h.G_upper_half hs hp).1.le
  · have ht : 3 ≤ |z.re| := by rcases hz with hl|hr; exact (hs hl.le).elim; linarith
    rw [abs_of_pos hp] at hs
    linarith only [hs,(abs_lt.mp (end_im h ht)).1]

theorem advance_below (h : Certificate L) (hz : z ∈ zone) (hi : z.im < 0) :
    (advance L z).im < θ L := by
  rw [advance_im,add_lt_iff_neg_right]
  by_cases hs : |z.im| ≤ 2.43
  · have hh := (h.G_upper_half (z := -z) (by simpa) (by rwa [neg_im,neg_pos])).1
    rwa [G_odd,neg_im,neg_pos] at hh
  · have ht : 3 ≤ |z.re| := by rcases hz with hl|hr; exact (hs hl.le).elim; linarith
    rw [abs_of_neg hi] at hs
    linarith only [hs,(abs_lt.mp (end_im h ht)).2]

theorem advance_rise (h : Certificate L) (hz : z ∈ zone) (hi : z.im ≤ 0) :
    z.im + 0.69 < (advance L z).im := by
  rw [advance_im]
  rcases hz with hs|ht
  · linarith only [log_increment h hs.le hi]
  · linarith only [(abs_lt.mp (end_im h (z := z) (by linarith))).1,h.theta.1]

theorem advance_end (h : Certificate L) (ht : 3 ≤ |z.re|) :
    z.im + 0.98 < (advance L z).im ∧ (advance L z).im < z.im + 1.438 ∧
    |(advance L z).re - z.re| < 0.42 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (end_im h ht)
  rw [advance_im,advance_re,← sub_re]
  exact ⟨by linarith only [hl,h.theta.1],by linarith only [hr,h.theta.2],
    (abs_re_le_norm _).trans_lt (h.G_end_bounds ht).1⟩

private theorem end_cancel (h : Certificate L) (hz : 4.4 < |z.re|) (hw : w ∈ zone)
    (he : G L z = G L w) : z = w := by
  have hz' := (abs_re_le_norm _).trans_lt (h.G_end_bounds (z := z) (by linarith)).1
  have hw' := real_change h hw
  rw [sub_re,he] at hz'
  rw [advance_re] at hw'
  obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz'
  obtain ⟨hw₁,hw₂⟩ := abs_lt.mp hw'
  have hh : ‖(G L z - z) - (G L w - w)‖ ≤ 0.1*‖z-w‖ := by
    rcases le_total 0 z.re with hp|hn
    · rw [abs_of_nonneg hp] at hz
      exact end_convex_bound h (convex_halfSpace_re_ge 3)
        (fun _ hu => le_trans hu (le_abs_self _)) (show 3 ≤ z.re by linarith)
        (show 3 ≤ w.re by linarith)
    · rw [abs_of_nonpos hn] at hz
      exact end_convex_bound h (convex_halfSpace_re_le (-3))
        (fun u hu => by change u.re ≤ -3 at hu; linarith [neg_le_abs u.re])
        (show z.re ≤ -3 by linarith) (show w.re ≤ -3 by linarith)
  rw [he,sub_sub_sub_cancel_left,norm_sub_rev] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hh]))

theorem advance_injective (h : Certificate L) : InjOn (advance L) zone := by
  intro z hz w hw he
  have hg : G L z = G L w := add_right_cancel he
  rcases hz with hs|ht
  · rcases hw with hs'|ht'
    · exact h.G_injective hs.le hs'.le hg
    · exact (end_cancel h ht' (Or.inl hs) hg.symm).symm
  · exact end_cancel h ht hw hg

end TetrationEnergy.Single.Orbit
