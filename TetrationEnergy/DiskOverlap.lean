import TetrationEnergy.QuadraticSector

/-! 접선만으로 영역을 대체하지 않고 지수함수의 이차 오차까지 포함한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Sector
open Set RealScale

private theorem sign_aux {y s a : ℝ} (hy : y*s < 0) (ha : 0 ≤ s*a) :
    y*a = -(|y| * |a|) := by
  rw [← abs_mul, abs_of_nonpos]
  · ring
  · have hs : s ≠ 0 := by intro h; simp [h] at hy
    apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero hs)
    convert mul_nonpos_of_nonpos_of_nonneg hy.le ha using 1
    ring

private theorem disk_test {P v : ℂ} (h : ‖v‖^2 + 2*P.im*v.im ≤ 0) :
    ‖P+v-(P.re:ℂ)‖ ≤ |P.im| ∧
    (‖v‖^2 + 2*P.im*v.im < 0 → ‖P+v-(P.re:ℂ)‖ < |P.im|) := by
  have he : ‖P+v-(P.re:ℂ)‖^2 = P.im^2 + (‖v‖^2 + 2*P.im*v.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hle : ‖P+v-(P.re:ℂ)‖ ≤ |P.im| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs, he]
    exact add_le_of_nonpos_right h
  refine ⟨hle,fun hlt => hle.lt_of_ne ?_⟩
  intro heq
  rw [heq, sq_abs] at he
  linarith

theorem exp_remainder {L : ℝ} {P v : ℂ} (hf : expMap L P = P)
    (hs : |L| * ‖v‖ ≤ 1) :
    ‖expMap L (P+v)-P‖ ≤ (2*‖P‖ * |L|)*‖v‖ ∧
    ‖expMap L (P+v)-P-(L*P)*v‖ ≤ ‖P‖ * |L|^2 * ‖v‖^2 := by
  have he : expMap L (P+v)-P = P * (Complex.exp (L*v)-1) := by
    unfold expMap at *
    rw [mul_add, Complex.exp_add, hf]
    ring
  have hn : ‖(L:ℂ)*v‖ ≤ 1 := by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hs
  rw [he, show P * (Complex.exp (L*v)-1) - (L*P)*v =
      P * (Complex.exp (L*v)-1-L*v) by ring, norm_mul, norm_mul]
  constructor
  · apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hn) (norm_nonneg P)).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hn) (norm_nonneg P)).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq (by ring)

structure Radius (L : ℝ) (P : ℂ) (s : ℝ) : Prop where
  fixed : expMap L P = P
  positive : 0 < ((L:ℂ)*P).re
  inward : P.im * s < 0
  small : |L| * |s| ≤ 1
  first : ‖(L:ℂ)*P‖ * |s| ≤ |P.im| * ((L:ℂ)*P).re
  second : ((2*‖P‖ * |L|)^2 + 2 * |P.im| * (‖P‖ * |L|^2)) * |s| ≤ |P.im| * ((L:ℂ)*P).re

/-- 고정점 조건을 주면 안쪽을 향하는 모든 충분히 작은 반지름에서 여유가 생긴다. -/
theorem small_radii {L : ℝ} {P : ℂ} (hf : expMap L P = P)
    (hd : 0 < ((L:ℂ)*P).re) (hy : P.im ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → P.im * s < 0 → Radius L P s := by
  let A := |P.im| * ((L:ℂ)*P).re
  let B := (2*‖P‖ * |L|)^2 + 2 * |P.im| * (‖P‖ * |L|^2)
  have ha : 0 < A := mul_pos (abs_pos.mpr hy) hd
  have hb : 0 ≤ B := by unfold B; positivity
  let δ := min (1/(1+|L|)) (min (A/(1+‖(L:ℂ)*P‖)) (A/(1+B)))
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro s hs hi
  obtain ⟨h₁,h₂,h₃⟩ := (show |s| < 1/(1+|L|) ∧
      |s| < A/(1+‖(L:ℂ)*P‖) ∧ |s| < A/(1+B) by
        simpa only [δ, lt_min_iff] using hs)
  have aux (x b : ℝ) (hx : 0 ≤ x) (h : |s| < b / (1+x)) : x * |s| ≤ b := by
    have ht := (lt_div_iff₀ (by positivity : 0 < 1+x)).mp h
    linarith [abs_nonneg s]
  exact ⟨hf,hd,hi,aux _ _ (abs_nonneg _) h₁,aux _ _ (norm_nonneg _) h₂,aux _ _ hb h₃⟩

/-- 밑 exp(π/2)에서는 P=i가 실제 고정점이고 이차 장벽의 수직 감쇠가 사라진다. -/
theorem cutoff :
    expMap (Real.pi/2) Complex.I = Complex.I ∧
    ∀ t : ℝ, (barrier Complex.I (↑(Real.pi/2 : ℝ) * Complex.I)
        (Complex.I - Complex.I * t)).re = 0 := by
  constructor
  · unfold expMap
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  · intro t
    rw [vertical_barrier]
    simp

private theorem overlap_pair {L s : ℝ} {P z : ℂ} (R : Radius L P s)
    (hz : z ∈ wedge P ((L:ℂ)*P) s) :
    (‖z - (P.re:ℂ)‖ ≤ |P.im| ∧ (0 < ‖z-P‖ → ‖z-P‖ < |s| → ‖z-(P.re:ℂ)‖ < |P.im|)) ∧
    (‖expMap L z - (P.re:ℂ)‖ ≤ |P.im| ∧ (0 < ‖z-P‖ → ‖z-P‖ < |s| →
      ‖expMap L z-(P.re:ℂ)‖ < |P.im|)) := by
  let d := (L:ℂ)*P
  let v := z-P
  have hd : 0 < d.re := R.positive
  have hs : ‖v‖ ≤ |s| := hz.1
  have h0 : 0 ≤ s*v.im := hz.2.2
  have h1 : d.re * ‖v‖^2 ≤ 2 * v.im * (d*v).im := by
    change d.re * ‖z-P‖^2 ≤ 2 * (z-P).im * (d*(z-P)).im
    rw [← wall_identity]
    exact le_add_of_nonneg_left hz.2.1
  by_cases hv : v = 0
  · have he : z = P := sub_eq_zero.mp hv
    rw [he,R.fixed]
    have h := disk_test (P := P) (v := 0) (by simp)
    simpa using And.intro h.1 h.1
  have hn := norm_pos_iff.mpr hv
  have h2 : 0 < v.im * (d*v).im := by nlinarith [mul_pos hd (sq_pos_of_pos hn)]
  have hb : 0 ≤ s*(d*v).im := by
    rcases mul_pos_iff.mp h2 with h | h
    · exact mul_nonneg (nonneg_of_mul_nonneg_left h0 h.1) h.2.le
    · have hsn : s ≤ 0 := le_of_not_gt fun h' => (mul_neg_of_pos_of_neg h' h.1).not_ge h0
      exact mul_nonneg_of_nonpos_of_nonpos hsn h.2.le
  have hp : d.re * ‖v‖ ≤ 2 * |v.im| * ‖d‖ ∧ d.re * ‖v‖ ≤ 2 * |(d*v).im| := by
    have hle : d.re * ‖v‖^2 ≤ 2 * |v.im| * |(d*v).im| := by
      rw [mul_assoc, ← abs_mul, abs_of_pos h2, ← mul_assoc]; exact h1
    have him := Complex.abs_im_le_norm (d*v)
    rw [norm_mul] at him
    constructor
    · apply le_of_mul_le_mul_right _ hn
      have h := hle.trans (mul_le_mul_of_nonneg_left him (by positivity))
      linarith
    · apply le_of_mul_le_mul_right _ hn
      have h := hle.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (by norm_num : (0:ℝ) ≤ 2))
          (abs_nonneg _))
      linarith
  have hz' : z = P+v := by unfold v; ring
  change (_ ∧ (0 < ‖v‖ → ‖v‖ < |s| → _)) ∧ (_ ∧ (0 < ‖v‖ → ‖v‖ < |s| → _))
  rw [hz']
  constructor
  · have hd' : 0 < ‖d‖ := hd.trans_le (Complex.re_le_norm d)
    have ht := (mul_le_mul_of_nonneg_left hs hd'.le).trans R.first
    have hh := mul_le_mul_of_nonneg_right ht hn.le
    change ‖d‖ * ‖v‖ * ‖v‖ ≤ |P.im| * d.re * ‖v‖ at hh
    have hf := mul_le_mul_of_nonneg_left hp.1 (abs_nonneg P.im)
    have he := sign_aux R.inward h0
    have eq := congrArg (fun t => ‖d‖*t) he
    have hh' : ‖v‖^2 + 2*P.im*v.im ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ hd'
      linarith
    refine ⟨(disk_test hh').1,fun _ hlt => (disk_test hh').2 ?_⟩
    have hstrict := mul_lt_mul_of_pos_right
      ((mul_lt_mul_of_pos_left hlt hd').trans_le R.first) hn
    change ‖d‖ * ‖v‖ * ‖v‖ < |P.im| * d.re * ‖v‖ at hstrict
    apply neg_of_mul_neg_right _ hd'.le
    linarith
  · obtain ⟨he,he'⟩ := exp_remainder R.fixed
      ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans R.small)
    let w := expMap L (P+v)-P
    have heq := sign_aux R.inward hb
    have her : P.im*(w.im-(d*v).im) ≤ |P.im| * (‖P‖ * |L|^2 * ‖v‖^2) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm (w-d*v)).trans he') (abs_nonneg _)
    have hsq : ‖w‖^2 ≤ ((2*‖P‖ * |L|)*‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have ht := (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ (2*‖P‖ * |L|)^2 + 2 * |P.im| * (‖P‖ * |L|^2))).trans R.second
    have hh := mul_le_mul_of_nonneg_right ht hn.le
    have hf := mul_le_mul_of_nonneg_left hp.2 (abs_nonneg P.im)
    have hfinal : ‖w‖^2 + 2*P.im*w.im ≤ 0 := by
      change _ ≤ |P.im| * d.re * ‖v‖ at hh
      linarith
    have hh' : ‖P+w-(P.re:ℂ)‖ ≤ |P.im| ∧
        (0 < ‖v‖ → ‖v‖ < |s| → ‖P+w-(P.re:ℂ)‖ < |P.im|) := by
      refine ⟨(disk_test hfinal).1,fun _ hlt => (disk_test hfinal).2 ?_⟩
      have hy : 0 < |P.im| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt R.inward))
      have ht' : ((2*‖P‖ * |L|)^2 + 2 * |P.im| * (‖P‖ * |L|^2)) * ‖v‖ <
          |P.im| * d.re := by
        by_cases h : 0 < (2*‖P‖ * |L|)^2 + 2 * |P.im| * (‖P‖ * |L|^2)
        · exact (mul_lt_mul_of_pos_left hlt h).trans_le R.second
        exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hn.le).trans_lt (mul_pos hy hd)
      linarith [mul_lt_mul_of_pos_right ht' hn]
    simpa only [w,add_sub_cancel] using hh'

theorem overlap {L s : ℝ} {P z : ℂ} (R : Radius L P s)
    (hz : z ∈ wedge P ((L:ℂ)*P) s) :
    ‖z - (P.re:ℂ)‖ ≤ |P.im| ∧ ‖expMap L z - (P.re:ℂ)‖ ≤ |P.im| :=
  ⟨(overlap_pair R hz).1.1,(overlap_pair R hz).2.1⟩

theorem strict_overlap {L s : ℝ} {P z : ℂ} (R : Radius L P s)
    (hz : z ∈ wedge P ((L:ℂ)*P) s) (hn : 0 < ‖z-P‖) (hs : ‖z-P‖ < |s|) :
    ‖z - (P.re:ℂ)‖ < |P.im| ∧ ‖expMap L z - (P.re:ℂ)‖ < |P.im| :=
  ⟨(overlap_pair R hz).1.2 hn hs,(overlap_pair R hz).2.2 hn hs⟩

end TetrationEnergy.Sector
