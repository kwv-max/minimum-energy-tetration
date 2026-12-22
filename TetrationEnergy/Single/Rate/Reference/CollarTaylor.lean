import TetrationEnergy.Single.Rate.Reference.CollarBase
import Mathlib.Analysis.Analytic.Order

/-! A two-point interpolation step. Factoring the other corner to
order k+1 before Taylor expansion leaves at least a simple zero at
both corners. Conjugation supplies the second half of the interpolant. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.Collar
open Complex Set Filter Topology
open scoped Real ComplexConjugate

variable {a b z : ℂ} {F J P : ℂ → ℂ} {T : ℝ}

theorem mirror_analytic (h : AnalyticAt ℂ P (conj z)) :
    AnalyticAt ℂ (Contour.mirror P) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  filter_upwards [Complex.continuous_conj.continuousAt.eventually h] with w hw
  exact differentiableAt_conj_conj_iff.mpr hw

theorem taylor_zero (h : AnalyticAt ℂ F 0) (h₀ : F 0 = 0) (k : ℕ) :
    ∃ P R : ℂ → ℂ, (∀ z, AnalyticAt ℂ P z) ∧ AnalyticAt ℂ R 0 ∧
      ∀ z : ℂ, F z = z * P z + z^(k+1) * R z := by
  obtain ⟨R,hr,he⟩ := h.exists_eq_sum_add_pow_mul (k+1)
  let P := fun z : ℂ => ∑ i ∈ Finset.range k,
    (z^i / ((i+1).factorial : ℂ)) * iteratedDeriv (i+1) F 0
  have hp (z : ℂ) : AnalyticAt ℂ P z := by
    unfold P
    exact Finset.analyticAt_fun_sum _ fun i _ => by fun_prop
  refine ⟨P,R,hp,hr,fun z => ?_⟩
  rw [he,Finset.sum_range_succ']
  simp only [smul_eq_mul,iteratedDeriv_zero,h₀,mul_zero,add_zero,P,Finset.mul_sum,
    pow_succ',mul_div_assoc,mul_assoc]

theorem local_interpolant (ha : a ≠ b) (hb : b ≠ 0)
    (hj : AnalyticAt ℂ J b⁻¹) (h₀ : J b⁻¹ = 0) (k : ℕ) :
    ∃ P R : ℂ → ℂ, (∀ z, AnalyticAt ℂ P z) ∧ AnalyticAt ℂ R b ∧
      ∀ᶠ z in 𝓝 b, J z⁻¹ = (z-a)^(k+1)*((z-b)*P (z-b) + (z-b)^(k+1)*R z) := by
  let F := fun q => J ((b+q)⁻¹) / (b+q-a)^(k+1)
  have hf : AnalyticAt ℂ F 0 := by
    have hc : AnalyticAt ℂ (fun q : ℂ => b+q) 0 := by fun_prop
    have hg : AnalyticAt ℂ J ((b+0)⁻¹) := by simpa using hj
    have hi : AnalyticAt ℂ (fun q => (b+q)⁻¹) 0 :=
      hc.inv (by simpa using hb)
    have hd : AnalyticAt ℂ (fun q => (b+q-a)^(k+1)) 0 := by fun_prop
    exact (hg.comp (f := fun q => (b+q)⁻¹) hi).div hd
      (pow_ne_zero (k+1) (by simpa using sub_ne_zero.mpr ha.symm))
  obtain ⟨P,R,hp,hr,he⟩ := taylor_zero hf (by simp [F,h₀]) k
  have hr' : AnalyticAt ℂ R (b-b) := by rwa [sub_self]
  refine ⟨P,fun z => R (z-b),hp,hr'.comp (f := fun z => z-b) (by fun_prop),?_⟩
  filter_upwards [eventually_ne_nhds ha.symm] with z hz
  have hh := he (z-b)
  simp only [F,add_sub_cancel] at hh
  exact (div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hz))).mp hh |>.trans (mul_comm _ _)

def hermite (T : ℝ) (k : ℕ) (P : ℂ → ℂ) (z : ℂ) : ℂ :=
  let a := circleMap 0 1 T
  let b := circleMap 0 1 (-T)
  diskFactor T z * ((z-a)^k * P (z-b) + (z-b)^k * Contour.mirror P (z-a))

theorem hermite_symmetry (k : ℕ) (P : ℂ → ℂ) (z : ℂ) :
    hermite T k P (conj z) = conj (hermite T k P z) := by
  simp only [hermite,Contour.factor_conj,Contour.mirror,map_add,map_mul,map_pow,map_sub,
    conj_circleMap_zero,neg_neg,starRingEnd_self_apply]
  ring

theorem hermite_analytic (k : ℕ) (hp : ∀ z, AnalyticAt ℂ P z) (z : ℂ) :
    AnalyticAt ℂ (hermite T k P) z := by
  have h₁ : AnalyticAt ℂ (fun w => P (w-circleMap 0 1 (-T))) z :=
    (hp _).comp (f := fun w => w-circleMap 0 1 (-T)) (by fun_prop)
  have h₂ : AnalyticAt ℂ (fun w => Contour.mirror P (w-circleMap 0 1 T)) z :=
    (mirror_analytic (hp _)).comp (f := fun w => w-circleMap 0 1 T) (by fun_prop)
  unfold hermite diskFactor
  exact AnalyticAt.mul (by fun_prop) (AnalyticAt.add
    (AnalyticAt.mul (by fun_prop) h₁) (AnalyticAt.mul (by fun_prop) h₂))

end TetrationEnergy.Single.Rate.Collar
