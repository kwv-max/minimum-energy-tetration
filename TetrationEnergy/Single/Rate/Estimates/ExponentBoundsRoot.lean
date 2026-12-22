import TetrationEnergy.Single.Rate.Estimates.ExponentBoundsBase

/-! One mean value step inside each certified bracket. The derivative
bounds use only the two endpoint sine and cosine enclosures. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.ExponentBounds
open Real Set Fixed

variable {L a b s₀ s₁ c₀ c₁ t₀ t₁ d₀ d₁ : ℝ}

private theorem slopes (left : End a s₀ s₁ c₀ c₁) (right : End b t₀ t₁ d₀ d₁)
    (hi : 0 < 1 - b*c₁/s₀) {x : ℝ} (hx : x ∈ Icc a b) :
    Box (((1 - x*cos x/sin x)^2 + x^2)/x)
      (((1 - b*c₁/s₀)^2 + a^2)/b) (((1 - a*d₀/t₁)^2 + b^2)/a) ∧
    Box ((1 - x*cos x/sin x)/x) ((1 - b*c₁/s₀)/b) ((1 - a*d₀/t₁)/a) := by
  have hx' : Box x a b := ⟨left.pos,hx.1,hx.2⟩
  have hb : b ≤ π/2 := by linarith only [right.top,pi_gt_three]
  have hs : Box (sin x) s₀ t₁ :=
    ⟨left.sine.pos,left.sine.lo.trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [left.pos,pi_pos]) (hx.2.trans hb) hx.1),
     (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx'.positive,pi_pos]) hb hx.2).trans
       right.sine.hi⟩
  have hc : Box (cos x) d₀ c₁ :=
    ⟨right.cosine.pos,right.cosine.lo.trans
      (cos_le_cos_of_nonneg_of_le_pi hx'.positive.le (by linarith [pi_pos]) hx.2),
     (cos_le_cos_of_nonneg_of_le_pi left.pos.le (by linarith [hx.2,pi_pos]) hx.1).trans
       left.cosine.hi⟩
  have h := Box.one.sub ((hx'.mul hc).div hs) hi
  exact ⟨(h.sq.add hx'.sq).div hx',h.div hx'⟩

private theorem ell_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (fun z => log (z / sin z)) ((1 - x*cos x/sin x)/x) x := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := ((hasDerivAt_id' x).fun_div (hasDerivAt_sin x) hs.ne').log (div_pos hx.1 hs).ne'
  have hx' := hx.1
  refine h.congr_deriv ?_
  field_simp

private theorem tighten {p q u v m n r s : ℝ}
    (left : End a s₀ s₁ c₀ c₁) (right : End b t₀ t₁ d₀ d₁)
    (root : Root L (θ L)) (ht : Box (θ L) a b)
    (hL : p ≤ log L ∧ log L ≤ q) (ha : Box (log (a/sin a)) u v)
    (hi : 0 < 1 - b*c₁/s₀) (hlo : 0 < p - v + a*c₀/s₁)
    (hm : 0 < m)
    (hl : m ≤ (p - v + a*c₀/s₁) / (((1 - a*d₀/t₁)^2 + b^2)/a))
    (hu : (q - u + a*c₁/s₀) / (((1 - b*c₁/s₀)^2 + a^2)/b) ≤ n)
    (hr : 0 < r) (hr' : r ≤ u + (1 - b*c₁/s₀)/b * m)
    (hs : v + (1 - a*d₀/t₁)/a * n ≤ s) :
    Box (θ L) (a+m) (a+n) ∧ Box (ℓ L) r s := by
  have h₀ := ((Box.point left.pos).mul left.cosine).div left.sine
  have he : Box (equation (θ L) - equation a) (p - v + a*c₀/s₁) (q - u + a*c₁/s₀) := by
    rw [root.eq_log,equation]
    exact ⟨hlo,by linarith only [hL.1,ha.hi,h₀.lo],by linarith only [hL.2,ha.lo,h₀.hi]⟩
  have hlt : a < θ L := ht.lo.lt_of_ne (by
    intro heq
    have hp := he.positive
    rw [heq,sub_self] at hp
    exact lt_irrefl _ hp)
  have hsub : Icc a (θ L) ⊆ Ioo 0 π :=
    fun _ hx => ⟨left.pos.trans_le hx.1,hx.2.trans_lt root.angle.2⟩
  have hbox : Ioo a (θ L) ⊆ Icc a b := fun _ hx => ⟨hx.1.le,hx.2.le.trans ht.hi⟩
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope equation
    (fun t => ((1 - t*cos t/sin t)^2 + t^2)/t) hlt
    (fun _ hz => (equation_deriv (hsub hz)).continuousAt.continuousWithinAt)
    (fun _ hz => equation_deriv (hsub (Ioo_subset_Icc_self hz)))
  have hd := (slopes left right hi (hbox hx)).1
  have hm' := (he.div hd).enclose hm hl hu
  rw [show (equation (θ L) - equation a) / (((1 - x*cos x/sin x)^2 + x^2)/x) = θ L - a by
    rw [hx',div_div_eq_mul_div]
    exact mul_div_cancel_left₀ _ he.positive.ne'] at hm'
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (fun t => log (t/sin t))
    (fun t => (1 - t*cos t/sin t)/t) hlt
    (fun _ hw => (ell_deriv (hsub hw)).continuousAt.continuousWithinAt)
    (fun _ hw => ell_deriv (hsub (Ioo_subset_Icc_self hw)))
  have hℓ := (ha.add ((slopes left right hi (hbox hz)).2.mul hm')).enclose hr hr' hs
  rw [hz',div_mul_cancel₀ _ (sub_pos.mpr hlt).ne',add_sub_cancel] at hℓ
  have hθ := (Box.point left.pos).add hm'
  rw [add_sub_cancel] at hθ
  exact ⟨hθ,hℓ⟩

theorem two_data :
    Box (θ (log 2)) 1.086461157231 1.086461157489 ∧
    Box (ℓ (log 2)) 0.205110688442 0.205110688647 := by
  have h := tighten (m := 0.000000001231) (n := 0.000000001489)
    (r := 0.205110688442) (s := 0.205110688647)
    two_left two_right two_bracket.root two_bracket.theta log_log_two left_two
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem e_data :
    Box (θ 1) 1.337235701362 1.337235701490 ∧
    Box (ℓ 1) 0.318131505123 0.318131505284 := by
  have h := tighten (m := 0.000000001362) (n := 0.00000000149)
    (r := 0.318131505123) (s := 0.318131505284)
    e_left e_right e_bracket.root e_bracket.theta
    (show 0 ≤ log 1 ∧ log 1 ≤ 0 by simp) left_e
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end TetrationEnergy.Single.Rate.ExponentBounds

