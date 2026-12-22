import TetrationEnergy.Single.Rate.Fourier.MomentLaplace

/-! Radial separation on a fixed interior line of the strip. The square root
cancels the radial part of the Hardy growth bound on the same line. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric Strip
open Complex (I)
open scoped ComplexConjugate
variable {T d ν a b y c K : ℝ} {S M E A : ℂ → ℂ}

def stripMoment (T : ℝ) (E A : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (chi T z)^n * E z * (Contour.root T (chi T z) * A (chi T z))

private theorem chi_lower {z : ℂ} (hT : T ∈ Ioo 0 π) (hz : z ∈ openStrip) :
    sin T * sin z.im * exp (-|z.re|) ≤ 1 - ‖chi T z‖^2 := by
  let D := ‖1 - circleMap 0 1 T * Complex.exp z‖
  have hp : 0 < D := norm_pos_iff.mpr (chi_den_ne hT (open_subset_closed hz))
  have hD : D ≤ 1 + exp z.re := by
    apply (norm_sub_le _ _).trans_eq
    rw [norm_one,norm_mul,Complex.norm_exp]
    simp
  have h : exp (-|z.re|) * D^2 ≤ 4 * exp z.re := by
    rcases le_total z.re 0 with hn|hn
    · have he := Real.exp_le_one_iff.mpr hn
      rw [abs_of_nonpos hn,neg_neg,mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith : D^2 ≤ 4) (exp_pos _).le
    · have he := Real.one_le_exp_iff.mpr hn
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le (show D ≤ 2 * exp z.re by linarith) 2)
        (exp_pos _).le).trans_eq
      rw [abs_of_nonneg hn,Real.exp_neg]
      field_simp
      ring
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have ht := sin_pos_of_pos_of_lt_pi hz.1 hz.2
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc,show (1 - ‖chi T z‖^2) * D^2 = _ from chi_gap hT (open_subset_closed hz)]
  exact (mul_le_mul_of_nonneg_left h (mul_pos hs ht).le).trans_eq (by ring)

private theorem chi_power {z : ℂ} (hT : T ∈ Ioo 0 π) (hz : z ∈ openStrip) (n : ℕ) :
    let k := sin T * sin z.im / 2
    ‖chi T z‖^n ≤ exp k * exp (-(k*((n:ℝ)+1)*exp (-|z.re|))) := by
  let k := sin T * sin z.im / 2
  let r := exp (-|z.re|)
  have hr : r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hk : 0 < k := half_pos (mul_pos (sin_pos_of_pos_of_lt_pi hT.1 hT.2)
    (sin_pos_of_pos_of_lt_pi hz.1 hz.2))
  have hh : ‖chi T z‖ ≤ exp (-(k*r)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold k r
    nlinarith only [chi_lower hT hz,sq_nonneg (1 - ‖chi T z‖)]
  change _ ≤ exp k * exp (-(k*((n:ℝ)+1)*r))
  apply (pow_le_pow_left₀ (norm_nonneg _) hh n).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_of_le_one_right hk.le hr]

private theorem root_bound {z : ℂ} (hT : T ∈ Ioo 0 π) (hz : z ∈ openStrip)
    (hg : Contour.Growth A K) :
    ‖Contour.root T (chi T z) * A (chi T z)‖ ≤ K * √(sin T / sin z.im) := by
  rw [norm_mul,Contour.root_norm (chi_mem_away hT (open_subset_closed hz))]
  apply (mul_le_mul_of_nonneg_left (hg _ (chi_mem_disk hT hz)) (Real.sqrt_nonneg _)).trans_eq
  rw [← chi_ratio hT hz,Real.sqrt_div (norm_nonneg _)]
  ring

theorem TailStrip.shift_bound (h : TailStrip T ν a b y S M E)
    (hT : T ∈ Ioo 0 π) (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ioo 0 π) (hs' : s ∈ Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : ℂ → ℂ) (K : ℝ), Contour.Growth A K →
      ‖∫ x, Strip.trace (stripMoment T E A n) s x‖ ≤ C * K * decay ν n := by
  obtain ⟨D,hD,hb⟩ := h.bound
  let k := sin T * sin s / 2
  have h1 := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have h2 := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hk : 0 < k := half_pos (mul_pos h1 h2)
  have hg := Real.Gamma_pos_of_pos hν
  refine ⟨2 * (exp k * D * √(sin T / sin s)) * ((1/k)^ν * Gamma ν),by positivity,?_⟩
  intro n A K hA
  have hK := hA.nonneg
  apply le_trans _ (le_of_eq (show (2 * (exp k * D * (K * √(sin T / sin s))) *
    ((1/k)^ν * Gamma ν)) * decay ν n = _ by ring))
  apply moment_laplace n hν hk (by positivity)
  intro x
  let z : ℂ := (x:ℂ) + s * I
  have hz : z ∈ openStrip := by simpa [z,openStrip] using hs
  have hx : z.re = x := by simp [z]
  have hy : z.im = s := by simp [z]
  have hp := chi_power hT hz n
  have he := hb z (show z ∈ collar a b by simpa [z,collar] using hs')
  have hr := root_bound hT hz hA
  rw [hy,hx] at hp
  rw [hx] at he
  rw [hy] at hr
  change ‖stripMoment T E A n z‖ ≤ _
  rw [stripMoment,norm_mul,norm_mul,norm_pow]
  apply (mul_le_mul (mul_le_mul hp he (norm_nonneg _) (by positivity))
    hr (norm_nonneg _) (by positivity)).trans_eq
  unfold k
  ring

end TetrationEnergy.Single.Rate

