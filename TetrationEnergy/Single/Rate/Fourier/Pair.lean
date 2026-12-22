import TetrationEnergy.Single.Rate.Fourier.PairMoment
import TetrationEnergy.Single.Rate.Fourier.PairQuotient

/-!
# Angular estimate for the difference from the limiting profile

One analytic probe measures both the polynomial remainder on the
exterior path and the positive modes of the common profile. Its size
depends only on the gauge of the subtracted fields.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Real MeasureTheory

variable {L κ T d ν : ℝ} {X U S H : ℂ → ℂ} {n : ℕ}

/-- Exact signed pairing, before any estimate of the two contributions. -/
theorem angular_probe (hL : 0 < L) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U)
    (hp : Contour.ExteriorPath κ T U) (hs : Profile L T d X H S)
    (v : Data n) (hg : v.Glued L) :
    ∃ A : ℂ → ℂ, Contour.Test T (exteriorDen T U) A (Real.sqrt 2 * gauge L T X S n v) ∧
      CornerControl T (1/2-d) A ∧
      Arc.angularForm T (first X S v) (second L X S v) =
        -(Contour.arcPair T U (exteriorDen T U) v A).re +
        (∫ t in (-T)..(2*π-T), moment T S A (n+1) t).re := by
  obtain ⟨A,ha,hc,he⟩ := exists_pair_test hx hL hs hu.exponent.le hu.reciprocal v hg
  refine ⟨A,ha,hc,?_⟩
  rw [pair_shift hL hx hs.control hc v he,
    Contour.angularForm_eq (hp.geometry hκ hx hu) hx.angle hu.exponent.le hx.exponent
      hu.reciprocal (fun _ ht => hu.left hx ht) (fun _ ht => hu.right hx ht) v ha hc he]

private theorem pair_decay_le (hν : 0 < ν) (n : ℕ) : decay ν (n+1) ≤ decay ν n := by
  unfold decay
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hν.le)
  push_cast
  linarith

/-- The constant is uniform in the order, polynomial and tail. -/
theorem angular_bound (hL : 0 < L) (hκ : 0 < κ)
    (hx : DiskGeometry T d X) (hu : ExteriorMap L κ T d X U)
    (hp : Contour.ExteriorPath κ T U) (hs : Profile L T d X H S)
    (hm : SmallMoments T d ν S) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (v : Data n), v.Glued L →
      |Arc.angularForm T (first X S v) (second L X S v)| ≤
        C * gauge L T X S n v * budget κ ν v := by
  obtain ⟨C,hC,hb⟩ := Contour.arcPair_bound (hp.geometry hκ hx hu)
  obtain ⟨D,hD,hm⟩ := hm
  refine ⟨max C D * Real.sqrt 2,by positivity,?_⟩
  intro n v hg
  obtain ⟨A,ha,hc,he⟩ := angular_probe hL hκ hx hu hp hs v hg
  let K := Real.sqrt 2 * gauge L T X S n v
  have hk : 0 ≤ K := ha.growth.nonneg
  have h₁ : |(Contour.arcPair T U (exteriorDen T U) v A).re| ≤
      max C D * K * κ^(n+1) * ‖v.tail‖ := by
    refine (Complex.abs_re_le_norm _).trans ((hb v ha).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C D) hk)
        (by positivity)) (norm_nonneg _)
  have h₂ : |(∫ t in (-T)..(2*π-T), moment T S A (n+1) t).re| ≤
      max C D * K * decay ν n := by
    have ht := hm (n+1) A K ha.diff hc ha.growth
    refine (Complex.abs_re_le_norm _).trans (ht.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right C D) hk)
      (pair_decay_le hν n) (by unfold decay; positivity) (by positivity)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold budget K
  ring

end TetrationEnergy.Single.Rate
