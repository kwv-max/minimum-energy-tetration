import TetrationEnergy.Single.RealFixed.Geometric.Estimates
import TetrationEnergy.Single.RealFixed.Geometric.FixedPoints

/-! Explicit geometric error bounds with no fixed point, smoothness or stability input. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set Filter Topology

/-- One constant for every admissible near-minimizer and every real height above −2. -/
structure GeometricResults (L p q : ℝ) (H : ℝ → ℝ) : Prop extends Results L p H where
  lower : p < exp 1
  upper : exp 1 < q
  pair : ∀ x, exp (L*x) = x ↔ x = p ∨ x = q
  geometric_error : ∀ M : ℝ, 0 ≤ M → ∀ J : ℕ,
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J,
        Bounds L H j (Ioi (-2)) g (C * (k:ℝ) * (p/q)^k)

theorem Param.geometric_result {L q : ℝ} (p : Param L) (ht : p.t < 1)
    (hq : exp 1 < q) (he : exp (L*q) = q) :
    GeometricResults L (exp p.t) q p.speed := by
  have hp := exp_lt_exp.mpr ht
  have h₁ := (one_lt_div (exp_pos p.t)).mpr (hp.trans hq)
  refine ⟨p.result,hp,hq,fixed_points p hq he,fun M hM J => ?_⟩
  simpa only [one_div,inv_div] using p.geometric ht h₁ (p.ratio he) hM J

theorem geometric_subcritical {a : ℝ} (ha : 1 < a) (hb : a < exp (1 / exp 1)) :
    ∃ p q H, GeometricResults (log a) p q H := by
  have hl := Real.log_pos ha
  have hu := (Real.log_lt_iff_lt_exp (zero_lt_one.trans ha)).mpr hb
  obtain ⟨p⟩ := param_of_le hl hu.le
  obtain ⟨q,hq,he⟩ := second_exists hl hu
  exact ⟨_,_,_,p.geometric_result (p.strict hu) hq he⟩

/-- The ratio s = q/p can itself be used to choose the base. -/
theorem geometric_of_ratio {s : ℝ} (hs : 1 < s) :
    let μ := log s / (s-1)
    let p := exp μ
    ∃ H, GeometricResults (μ/p) p (p*s) H := by
  have h₀ := zero_lt_one.trans hs
  have h₁ := sub_pos.mpr hs
  let μ := log s / (s-1)
  let L := μ / exp μ
  have ht : 0 < μ := div_pos (log_pos hs) h₁
  have ht' : μ < 1 := (div_lt_one h₁).mpr (log_lt_sub_one_of_pos h₀ hs.ne')
  let p : Param L := ⟨μ,ht,ht'.le,div_mul_cancel₀ _ (exp_pos _).ne'⟩
  have hf : p.F s = s := by
    change exp (log s/(s-1)*(s-1)) = s
    rw [div_mul_cancel₀ _ h₁.ne',exp_log h₀]
  have he : exp (L * (exp p.t * s)) = exp p.t * s := by
    rw [← p.rescale,hf]
  have hq : exp 1 < exp p.t * s := by
    by_contra! hu
    have h₂ := exp_le_exp.mp (he.le.trans hu)
    let r : Param L := ⟨L*(exp p.t*s),mul_pos p.Lpos (mul_pos (exp_pos _) h₀),
      h₂,by rw [he]⟩
    have hd := p.result.first.unique r.result.first
    exact (lt_mul_of_one_lt_right (exp_pos _) hs).ne (hd.trans he)
  exact ⟨_,p.geometric_result ht' hq he⟩

theorem geometric_sqrt_two :
    ∃ H, GeometricResults (log (√2)) 2 4 H := by
  have h := geometric_of_ratio (show (1:ℝ)<2 by norm_num)
  dsimp only at h
  rw [show (2:ℝ)-1 = 1 by norm_num, div_one, exp_log (by norm_num : (0:ℝ)<2),
    show (2:ℝ)*2 = 4 by norm_num] at h
  rwa [Real.log_sqrt (by norm_num)]

end TetrationEnergy.Single.RealFixed
