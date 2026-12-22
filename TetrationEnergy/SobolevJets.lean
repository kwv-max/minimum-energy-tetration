import TetrationEnergy.ScaleExistence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.AbsMax

/-! 도함수의 L² 튜플로 표현한 일차원 약미분과 끝점 조건. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open MeasureTheory Set
open scoped RealInnerProductSpace

abbrev μ := volume.restrict (Icc (0 : ℝ) 1)
abbrev H := Lp ℝ 2 μ
abbrev Space (k : ℕ) := PiLp 2 (fun _ : Fin k => H)
variable {k : ℕ}

private theorem ae_unit : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

def kernel (t x : ℝ) := if t < x then x-1 else x

theorem kernel_mem (t : ℝ) : MemLp (kernel t) 2 μ := by
  have hm : Measurable (kernel t) := by
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.sub measurable_const) measurable_id
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_unit] with x hx
  rw [Real.norm_eq_abs]
  rcases hx with ⟨hx,hy⟩
  unfold kernel
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

def K (t : ℝ) : H := (kernel_mem t).toLp _
def oneH : H := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _

private theorem unit_norm (u : H) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) : ‖u‖ ≤ 1 := by
  have he : measureUnivNNReal μ = 1 := by
    simp [measureUnivNNReal, μ, Real.volume_Icc]
  simpa [he] using Lp.norm_le_of_ae_bound zero_le_one h

theorem norm_K (t : ℝ) : ‖K t‖ ≤ 1 := by
  apply unit_norm
  filter_upwards [ae_unit,(kernel_mem t).coeFn_toLp] with x hx he
  change ‖(kernel_mem t).toLp _ x‖ ≤ 1
  rw [he, Real.norm_eq_abs]
  rcases hx with ⟨hx,hy⟩
  unfold kernel
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_oneH : ‖oneH‖ ≤ 1 := by
  apply unit_norm
  filter_upwards [(memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp] with x hx
  change ‖(memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _ x‖ ≤ 1
  rw [hx, norm_one]

/-- 배열의 i번째 칸은 정규화 전의 (i+1)차 도함수다. -/
def entry (k i : ℕ) : Space k →L[ℝ] H :=
  if h : i < k then PiLp.proj 2 (fun _ : Fin k => H) ⟨i,h⟩ else 0

def pairing (k i : ℕ) (w : H) : Space k →L[ℝ] ℝ :=
  (innerSL ℝ w).comp (entry k i)

/-- 연속 대표의 점값. u(t) = ∫u + ∫(x−1_{x>t})u'(x) dx. -/
def traceAt (k i : ℕ) (t : ℝ) : Space k →L[ℝ] ℝ :=
  pairing k i oneH + pairing k (i+1) (K t)

theorem trace_bound (u : Space k) (i : ℕ) (t : ℝ) :
    |traceAt k i t u| ≤ ‖entry k i u‖ + ‖entry k (i+1) u‖ := by
  change |⟪oneH,entry k i u⟫ + ⟪K t,entry k (i+1) u⟫| ≤ _
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) norm_oneH))
    ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_K _)))

/-- 영인 끝값을 갖는 C¹ 시험함수. -/
structure Test where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ 1 φ
  atLeft : φ 0 = 0
  atRight : φ 1 = 0
  mem : MemLp φ 2 μ
  mem' : MemLp (deriv φ) 2 μ

def weakRow (k i : ℕ) (q : Test) : Space k →L[ℝ] ℝ :=
  pairing k i (q.mem'.toLp _) + pairing k (i+1) (q.mem.toLp _)

/-- 가중치를 풀기 전의 약미분 제약. -/
def Weak (u : Space k) : Prop :=
  ∀ i : ℕ, i+1 < k → ∀ q : Test, weakRow k i q u = 0

/-- n차에서 g(exp(Lx))의 오른쪽 제트와 L exp(Lx)g(x)의 왼쪽 제트를 비교한다.
g(0)=1, g(1)=L을 미리 대입하므로 n≥2일 때 상수항은 L^(n+1)이다. -/
def jetRow (k n : ℕ) (L : ℝ) : Space k →L[ℝ] ℝ :=
  ∑ i ∈ Finset.range n,
    ((iteratedDeriv n (fun x : ℝ => (Real.exp (L*x)-1)^(i+1)) 0 /
      ((i+1).factorial : ℝ)) • traceAt k i 1 -
    ((n.choose (i+1) : ℝ) * L^(n-i)) • traceAt k i 0)

/-- 시작값 1에서의 원시함수가 끝점 접합을 만족하는 미분 자료. -/
def Admissible (k : ℕ) (L : ℝ) : Set (Space k) :=
  {u | Weak u ∧ pairing k 0 oneH u = L-1 ∧ pairing k 1 oneH u = L ∧
    ∀ n : ℕ, 2 ≤ n → n < k → jetRow k n L u = L^(n+1)}

theorem closed_admissible (k : ℕ) (L : ℝ) : IsClosed (Admissible k L) := by
  simp only [Admissible, Weak, setOf_and, setOf_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_const

private theorem combine {u v : Space k} {a b : ℝ} (hab : a + b = 1)
    (F : Space k →L[ℝ] ℝ) {c : ℝ} (hu : F u = c) (hv : F v = c) :
    F (a • u + b • v) = c := by
  rw [map_add, map_smul, map_smul, hu, hv, ← add_smul, hab, one_smul]

theorem convex_admissible (k : ℕ) (L : ℝ) : Convex ℝ (Admissible k L) := by
  rintro u ⟨wu,u0,u1,uj⟩ v ⟨wv,v0,v1,vj⟩ a b _ _ hab
  exact ⟨fun i hi q => combine hab _ (wu i hi q) (wv i hi q),
    combine hab _ u0 v0, combine hab _ u1 v1,
    fun n hn hnk => combine hab _ (uj n hn hnk) (vj n hn hnk)⟩

theorem excludes_zero (k : ℕ) (L : ℝ) : (0 : Space k) ∉ Admissible k L := by
  rintro ⟨_,h₀,h₁,_⟩
  rw [map_zero] at h₀ h₁
  linarith

end TetrationEnergy.Jets
