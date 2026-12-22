import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Periodic functions on convex domains

If an open region contains both endpoints of an integer translation,
convexity keeps every intermediate translate in the same region. Thus
the local periodicity hypothesis suffices to descend through an exponential.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Complex
open scoped Real

variable {a b R : ℝ} {D σ z w : ℂ} {s : Set ℂ} {f : ℂ → ℂ}

def halfBand (a b R : ℝ) : Set ℂ := {z | z.im ∈ Ioo a b ∧ z.re < R}

theorem halfBand_open (a b R : ℝ) : IsOpen (halfBand a b R) :=
  (isOpen_Ioo.preimage continuous_im).inter (isOpen_lt continuous_re continuous_const)

theorem halfBand_convex (a b R : ℝ) : Convex ℝ (halfBand a b R) :=
  ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)).inter
    (convex_halfSpace_re_lt R)

theorem halfBand_mono {r : ℝ} (hr : r ≤ R) : halfBand a b r ⊆ halfBand a b R :=
  fun _ hz => ⟨hz.1,hz.2.trans_le hr⟩

private theorem periodic_nat (hc : Convex ℝ s)
    (hp : ∀ z ∈ s, z+D ∈ s → f (z+D) = f z) (hz : z ∈ s)
    (n : ℕ) (hw : z + n • D ∈ s) : f (z + n • D) = f z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < ((n+1:ℕ):ℝ) := by positivity
    have ht : (n:ℝ) / ((n+1:ℕ):ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hpos).mpr (by exact_mod_cast n.le_succ)⟩
    have hm := hc.add_smul_mem hz hw ht
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ hpos.ne',
      Nat.cast_smul_eq_nsmul] at hm
    rw [succ_nsmul,← add_assoc] at hw ⊢
    exact (hp _ hm hw).trans (ih hm)

theorem periodic_multiple (hc : Convex ℝ s)
    (hp : ∀ z ∈ s, z+D ∈ s → f (z+D) = f z) (hz : z ∈ s)
    (n : ℤ) (hw : z + n • D ∈ s) : f (z + n • D) = f z := by
  rcases le_total 0 n with h|h
  · have hn : n • D = n.toNat • D := by
      rw [← natCast_zsmul,Int.toNat_of_nonneg h]
    rw [hn] at hw ⊢
    exact periodic_nat hc hp hz _ hw
  · have he : z + n • D + (-n).toNat • D = z := by
      rw [← natCast_zsmul,Int.toNat_of_nonneg (neg_nonneg.mpr h),neg_smul,add_neg_cancel_right]
    have hu := periodic_nat hc hp hw (-n).toNat (he.symm ▸ hz)
    rwa [he,eq_comm] at hu

/-- Every period orbit meets the open horizontal strip. -/
theorem period_shift (hd : 0 < D.im) (hw : D.im < b-a) (z : ℂ) :
    ∃ n : ℤ, (z + n • D).im ∈ Ioo a b := by
  obtain ⟨n,⟨hn,hb⟩,_⟩ := existsUnique_add_zsmul_mem_Ioc hd z.im a
  exact ⟨n,by rw [add_im,im_zsmul]; exact ⟨hn,by linarith⟩⟩

theorem period_factor_ne (hs : σ * D = 2 * (π:ℂ) * I) : σ ≠ 0 := by
  apply left_ne_zero_of_mul
  rw [hs]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-- The integer translates are exactly the fibers of the exponential coordinate. -/
theorem period_fiber (hs : σ * D = 2 * (π:ℂ) * I) :
    exp (σ*z) = exp (σ*w) ↔ ∃ n : ℤ, z = w + n • D := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp h
    refine ⟨n,mul_left_cancel₀ (period_factor_ne hs) ?_⟩
    rw [mul_add,mul_smul_comm,hs,zsmul_eq_mul]
    exact hn
  · rintro ⟨n,rfl⟩
    rw [mul_add,mul_smul_comm,hs,exp_periodic.zsmul n]

/-- Descent holds on the entire exponential image. A local inverse of the
exponential proves analyticity independently of the choice of representatives. -/
theorem periodic_descent (ho : IsOpen s) (hc : Convex ℝ s)
    (hs : σ * D = 2 * (π:ℂ) * I) (ha : AnalyticOnNhd ℂ f s)
    (hp : ∀ z ∈ s, z+D ∈ s → f (z+D) = f z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g ((fun z => exp (σ*z)) '' s) ∧
      ∀ z ∈ s, f z = g (exp (σ*z)) := by
  let q := fun z => exp (σ*z)
  let g := f ∘ Function.invFunOn q s
  have he : EqOn f (g ∘ q) s := by
    intro z hz
    have hw := Function.invFunOn_apply_mem (f := q) hz
    obtain ⟨n,hn⟩ := (period_fiber hs).mp (Function.invFunOn_apply_eq (f := q) hz)
    rw [hn] at hw
    change f z = f (Function.invFunOn q s (q z))
    rw [hn]
    exact (periodic_multiple hc hp hz n hw).symm
  refine ⟨g,?_,fun _ hz => he hz⟩
  rintro _ ⟨z,hz,rfl⟩
  have hq : AnalyticAt ℂ q z := (analyticAt_const.mul analyticAt_id).cexp
  have hd : deriv q z ≠ 0 := by
    have hd := (((hasDerivAt_id' z).const_mul σ).cexp).deriv
    exact hd.trans_ne (mul_ne_zero (exp_ne_zero _) (mul_ne_zero (period_factor_ne hs) one_ne_zero))
  exact (analyticAt_comp_iff_of_deriv_ne_zero hq hd).mp
    ((ha z hz).congr (he.eventuallyEq_of_mem (ho.mem_nhds hz)))

/-- Translating the strip covers the plane. The extensions agree on every
overlap and take no new values. -/
theorem periodic_strip_extension (hd : 0 < D.im) (hw : D.im < b-a)
    (ha : AnalyticOnNhd ℂ f {z : ℂ | z.im ∈ Ioo a b})
    (hp : ∀ z : ℂ, z.im ∈ Ioo a b → (z+D).im ∈ Ioo a b → f (z+D) = f z) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Function.Periodic F D ∧
      (∀ z : ℂ, z.im ∈ Ioo a b → f z = F z) ∧
      range F ⊆ f '' {z : ℂ | z.im ∈ Ioo a b} := by
  choose n hn using period_shift hd hw
  let F := fun z => f (z + n z • D)
  have hc : Convex ℝ {z : ℂ | z.im ∈ Ioo a b} :=
    (convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)
  have he (z : ℂ) (k : ℤ) (hk : (z + k • D).im ∈ Ioo a b) :
      F z = f (z + k • D) := by
    have e : z + k • D + (n z - k) • D = z + n z • D := by rw [sub_smul]; abel
    have hu := periodic_multiple hc hp hk (n z - k) (by rw [e]; exact hn z)
    rw [e] at hu
    exact hu
  refine ⟨F,?_,?_,?_,?_⟩
  · intro z
    let u := fun w : ℂ => w + n z • D
    have hu : Continuous u := continuous_id.add continuous_const
    have hs : ∀ᶠ w in 𝓝 z, (u w).im ∈ Ioo a b :=
      (continuous_im.comp hu).continuousAt.eventually (isOpen_Ioo.mem_nhds (hn z))
    apply ((ha _ (hn z)).differentiableAt.comp z
      (show DifferentiableAt ℂ u z from differentiableAt_id.add_const _)).congr_of_eventuallyEq
    filter_upwards [hs] with w hw' using he w (n z) hw'
  · intro z
    have e : z + D + (n z - 1) • D = z + n z • D := by rw [sub_smul,one_smul]; abel
    exact (he (z + D) (n z - 1) (by rw [e]; exact hn z)).trans (congrArg f e)
  · intro z hz
    simpa using (he z 0 (by simpa using hz)).symm
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,hn z,rfl⟩

/-- A bounded holomorphic function on an open strip wider than a period
is constant if it is periodic wherever the two values are defined. -/
theorem periodic_strip_const (hd : 0 < D.im) (hw : D.im < b-a)
    (ha : AnalyticOnNhd ℂ f {z : ℂ | z.im ∈ Ioo a b})
    (hp : ∀ z : ℂ, z.im ∈ Ioo a b → (z+D).im ∈ Ioo a b → f (z+D) = f z)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.im ∈ Ioo a b → ‖f z‖ ≤ C) :
    ∃ c : ℂ, ∀ z : ℂ, z.im ∈ Ioo a b → f z = c := by
  obtain ⟨F,hF,_,he,hr⟩ := periodic_strip_extension hd hw ha hp
  obtain ⟨C,_,hC⟩ := hg
  have hb : Bornology.IsBounded (range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C,?_⟩
    intro w hw'
    obtain ⟨z,hz,rfl⟩ := hr hw'
    exact hC z hz
  exact ⟨F 0,fun z hz => (he z hz).trans (hF.apply_eq_apply_of_bounded hb z 0)⟩

end TetrationEnergy.Single.Rate
