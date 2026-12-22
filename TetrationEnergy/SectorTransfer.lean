import TetrationEnergy.UniformLimit
import Mathlib.Analysis.Complex.AbsMax

/-! 노트 VIII의 부채꼴 최대원리와 적분 단계.
정밀한 지수 대신 밑 2, e에서 쓸 수 있는 1/k 이득을 목표로 한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.RealScale
open Set MeasureTheory Filter

/-- 수직 경로에서 복소 거듭제곱의 가지 선택이 필요 없는 이차 장벽. -/
def barrier (P d z : ℂ) := -d * (z-P)^2

theorem vertical_barrier (P d : ℂ) (t : ℝ) :
    (barrier P d (P - Complex.I * t)).re = d.re * t^2 := by
  have he : barrier P d (P - Complex.I * t) = d * (t:ℂ)^2 := by
    unfold barrier
    rw [sub_right_comm, sub_self, zero_sub, neg_sq, mul_pow, Complex.I_sq]
    ring
  rw [he]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

theorem vertical_kernel {P d v : ℂ} {t C : ℝ} (hd : 0 < d.re) (hv : ‖v‖ ≤ C * t^2) :
    ‖v‖ ≤ C / d.re * (barrier P d (P - Complex.I * t)).re := by
  rw [vertical_barrier, ← mul_assoc, div_mul_cancel₀ C hd.ne']
  exact hv

/-- W는 부채꼴에서 양의 실수부를 갖는 장벽, J는 접합 오차다. -/
theorem weighted_max {U : Set ℂ} {J W : ℂ → ℂ} {A : ℝ} {k : ℕ}
    (hu : Bornology.IsBounded U) (hj : DiffContOnCl ℂ J U) (hw : DiffContOnCl ℂ W U)
    (h : ∀ z ∈ frontier U, ‖J z‖ * Real.exp (k * (W z).re) ≤ A)
    {z : ℂ} (hz : z ∈ closure U) :
    ‖J z‖ * Real.exp (k * (W z).re) ≤ A := by
  let F := fun z => J z * Complex.exp ((k:ℂ) * W z)
  have hd : DiffContOnCl ℂ F U := by
    constructor
    · exact hj.differentiableOn.mul (hw.differentiableOn.const_mul (k:ℂ)).cexp
    · exact hj.continuousOn.mul (hw.continuousOn.const_mul (k:ℂ)).cexp
  have he (w : ℂ) : ‖F w‖ = ‖J w‖ * Real.exp (k * (W w).re) := by
    simp [F, Complex.norm_exp, Complex.mul_re]
  rw [← he]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hu hd
    (fun w h' => by rw [he]; exact h w h') hz

/-- 경계의 두 종류의 조건을 하나로 묶는다. -/
theorem boundary_weight {k : ℕ} {A b w j : ℝ} (hj : 0 ≤ j)
    (h : (w ≤ 0 ∧ j ≤ A) ∨ (w ≤ b ∧ j ≤ A / Real.exp (k * b))) :
    j * Real.exp (k * w) ≤ A := by
  rcases h with ⟨hw,hj'⟩ | ⟨hw,hj'⟩
  · exact (mul_le_of_le_one_right hj (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw))).trans hj'
  · exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (by positivity))) hj).trans
      ((le_div_iff₀ (Real.exp_pos _)).mp hj')

/-- 잔여 적분의 핵을 장벽의 실수부로 지배할 수 있을 때만 이 추정을 쓴다. -/
structure SectorData (k : ℕ) (A D : ℝ) where
  U : Set ℂ
  J : ℂ → ℂ
  W : ℂ → ℂ
  path : ℝ → ℂ
  kernel : ℝ → ℂ
  b : ℝ
  bounded : Bornology.IsBounded U
  holJ : DiffContOnCl ℂ J U
  holW : DiffContOnCl ℂ W U
  edge : ∀ z ∈ frontier U, ((W z).re ≤ 0 ∧ ‖J z‖ ≤ A) ∨
    ((W z).re ≤ b ∧ ‖J z‖ ≤ A / Real.exp (k * b))
  inside : ∀ t ∈ Icc (0:ℝ) 1, path t ∈ closure U
  kernel_bound : ∀ t ∈ Icc (0:ℝ) 1, ‖kernel t‖ ≤ D * (W (path t)).re
  int : IntegrableOn (fun t => kernel t * J (path t)) (Icc 0 1)

def SectorData.residue {k : ℕ} {A D : ℝ} (S : SectorData k A D) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, S.kernel t * S.J (S.path t)

theorem sector_integral {k : ℕ} {A D : ℝ} (S : SectorData k A D) (hk : 0 < k)
    (hD : 0 ≤ D) : ‖S.residue‖ ≤ D * A / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have pt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖S.kernel t * S.J (S.path t)‖ ≤ D * A / k := by
    have h := weighted_max S.bounded S.holJ S.holW
      (fun z hz => boundary_weight (norm_nonneg _) (S.edge z hz)) (S.inside t ht)
    rw [norm_mul, le_div_iff₀ hk']
    let w := (S.W (S.path t)).re
    have he : (k:ℝ)*w ≤ Real.exp (k*w) := by linarith [Real.add_one_le_exp ((k:ℝ)*w)]
    calc
      _ ≤ D * w * ‖S.J (S.path t)‖ * k := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (S.kernel_bound t ht) (norm_nonneg _)) hk'.le
      _ = D * (‖S.J (S.path t)‖ * (k*w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans h) hD
  have h := setIntegral_mono_on S.int.norm
    (integrableOn_const (C := D*A/k) (by simp [Real.volume_Icc])) measurableSet_Icc pt
  unfold SectorData.residue
  apply (norm_integral_le_integral_norm _).trans
  simpa [Measure.real, Real.volume_Icc] using h

/-- 양쪽 모서리의 잔여 적분과 그 밖의 오차를 분리한 경우의 전달 정리. -/
theorem rate_from_sectors (M : RealMultiOrderModel ℝ) {A D L : ℝ} (hD : 0 ≤ D)
    (decomp : ∀ k g, M.k0 ≤ k → M.admissible k g →
      M.quadEnergy k M.invY g ≤ M.logScale k * M.logScale k →
      M.LowBound k g → ∃ S T : SectorData k (A * Real.log k) D,
        M.supErr g ≤ ‖S.residue‖ + ‖T.residue‖ + L * (Real.log k / k)) :
    RateEstimate M (2*D*A + L) 1 := by
  intro k g hk ha he hx
  obtain ⟨S,T,hs⟩ := decomp k g hk ha he hx
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) (M.k0_ge_three.trans hk)
  refine hs.trans ((add_le_add (add_le_add (sector_integral S hk' hD)
    (sector_integral T hk' hD)) le_rfl).trans ?_)
  rw [Real.rpow_one]
  exact le_of_eq (by ring)

/-- 두 모서리의 경계 및 잔여 적분 자료로부터 최소쌍과 균등수렴을 얻는다. -/
theorem exists_unique_of_sectors (M : RealMultiOrderModel ℝ)
    {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, CompleteSpace (E k)] {A H L m B : ℝ} {G : ℂ → ℂ}
    (D : ∀ k, M.k0 ≤ k → HilbertImage M k (E k))
    (Dtr : ∀ k g, M.k0 ≤ k → M.admissible k g → TraceData M k g m)
    (hlog : ∀ k, M.k0 ≤ k → M.logScale k = Real.log (k : ℝ))
    (rep : Represents M G)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ G (Metric.ball (x : ℂ) M.Y))
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Metric.ball (x : ℂ) M.Y, LocalRemainder G z B)
    (hH : 0 ≤ H)
    (decomp : ∀ k g, M.k0 ≤ k → M.admissible k g →
      M.quadEnergy k M.invY g ≤ M.logScale k * M.logScale k →
      M.LowBound k g → ∃ S T : SectorData k (A * Real.log k) H,
        M.supErr g ≤ ‖S.residue‖ + ‖T.residue‖ + L * (Real.log k / k))
    (value : M.Fn → ℝ → ℝ)
    (hv : ∀ g x, x ∈ Icc (0:ℝ) 1 → dist (G x).re (value g x) ≤ M.supErr g) :
    ∃ (r : ℕ → ℝ) (g : ℕ → M.Fn),
      (∀ k, M.k0 ≤ k → IsLeastScale M k (r k) (g k)) ∧
      (∀ k, M.k0 ≤ k → ∀ s h, IsLeastScale M k s h → r k = s ∧ g k = h) ∧
      TendstoUniformlyOn (fun k => value (g k)) (fun x => (G x).re) atTop (Icc 0 1) := by
  exact exists_unique_uniform M D Dtr hlog rep hd hr zero_lt_one
    (rate_from_sectors M hH decomp) value hv

end TetrationEnergy.RealScale
