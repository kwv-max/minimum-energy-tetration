import TetrationEnergy.Single.Geometry.MapsContour

/-!
# Edge bounds for the overlap

For heights between 0 and θ the physical point lies in both endpoint
disks with radii given by P. Outside the central box the contour tail
bound applies directly. These two estimates leave only the lower edge
of the central box for scalar verification.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Real Warp Fixed
open Complex (I)
open scoped ComplexConjugate
variable {L T d κ p : ℝ} {z : ℂ}

def gauge (z : ℂ) := max ‖z‖ ‖z-1‖

@[fun_prop] theorem gauge_continuous : Continuous gauge := by unfold gauge; fun_prop

@[simp] theorem gauge_conj (z : ℂ) : gauge (conj z) = gauge z := by
  rw [gauge, gauge, show conj z - 1 = conj (z - 1) by simp, Complex.norm_conj, Complex.norm_conj]

private theorem chord (A E : ℂ) (h : 0 ≤ A.im * (A.im*E.re - A.re*E.im)) :
    ‖A + conj A*E‖ ≤ ‖A‖ * ‖1 + E‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  linear_combination 4*h

theorem sector_bound (hc : Certificate L) (hs : z.im ∈ Icc 0 (θ L))
    (hn : 1 + Complex.exp z ≠ 0) (hp : 0 ≤ p) :
    ‖J₀ L z - (p:ℂ)‖ ≤ ‖P L - (p:ℂ)‖ := by
  have ht := hc.root.angle
  have hY : 0 ≤ Y L := by linarith [hc.Y_range.1]
  have hsin : 0 ≤ sin z.im := sin_nonneg_of_mem_Icc ⟨hs.1,hs.2.trans ht.2.le⟩
  have hsin' : 0 ≤ sin (θ L-z.im) :=
    sin_nonneg_of_mem_Icc ⟨sub_nonneg.mpr hs.2,by linarith [hs.1, ht.2]⟩
  have hs' : 0 ≤ Y L * cos z.im - m L * sin z.im := by
    rw [m]
    have h : 0 ≤ Y L * sin (θ L-z.im) / sin (θ L) :=
      div_nonneg (mul_nonneg hY hsin') hc.root.sine.le
    rw [sin_sub] at h
    convert h using 1
    have := hc.root.sine
    field_simp
  have h : 0 ≤ (P L - (p:ℂ)).im *
      ((P L - (p:ℂ)).im * (Complex.exp z).re - (P L - (p:ℂ)).re * (Complex.exp z).im) := by
    simp only [P,Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re,sub_zero,
      Complex.exp_re,Complex.exp_im]
    apply mul_nonneg hY
    have hp' := mul_nonneg hp hsin
    linear_combination (exp z.re)*hs' + (exp z.re)*hp'
  rw [coordinate_eq _ hn, div_sub' hn, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
  refine le_trans (le_of_eq ?_) (chord (P L - (p:ℂ)) (Complex.exp z) h)
  apply congrArg norm
  simp only [map_sub, Complex.conj_ofReal]
  ring

theorem sector_gauge (hc : Certificate L) (hs : z.im ∈ Icc 0 (θ L))
    (hn : 1 + Complex.exp z ≠ 0) : gauge (J₀ L z) ≤ gauge (P L) := by
  simpa only [gauge, Complex.ofReal_zero, Complex.ofReal_one, sub_zero] using
    max_le_max (sector_bound hc hs hn (le_refl 0)) (sector_bound hc hs hn zero_le_one)

theorem gauge_left (h : Contour.PoleParameters T d (m L) (Y L))
    (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T) (hs : z.re ≤ -5) :
    gauge (J₀ L z) ≤ κ - 0.005 := by
  have hm := Contour.ray_margin (U := fun _ => J₀ L z) (z := 1) h hY hκ hs
    (by simp) (by simp)
  exact hm.trans (by linarith)

theorem gauge_tail (h : Contour.PoleParameters T d (m L) (Y L))
    (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T) (hs : 5 ≤ |z.re|) :
    gauge (J₀ L z) ≤ κ - 0.005 := by
  rcases le_abs.mp hs with hl|hr
  · have ht := gauge_left (z := -conj z) h hY hκ (by simpa using hl)
    rwa [J_reflect, gauge_conj] at ht
  exact gauge_left h hY hκ (by linarith)

theorem gauge_P (h : Contour.PoleParameters T d (m L) (Y L))
    (hY : 1 ≤ Y L) (hκ : κ = Y L*d/sin T) :
    gauge (P L) ≤ κ - 0.005 := by
  have ht := J_left L (f := fun x : ℝ => (x:ℂ)) (l := atBot) tendsto_id
  apply le_of_tendsto (gauge_continuous.continuousAt.tendsto.comp ht)
  filter_upwards [eventually_le_atBot (-5:ℝ)] with x hx using gauge_left h hY hκ hx

end TetrationEnergy.Single.Maps
