import TetrationEnergy.DiskOverlap

/-! 추상 부채꼴 자료를 지수함수와 절단 다항식의 접합 오차로 구성한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Sector
open Set RealScale MeasureTheory

/-- 하나의 모서리에서 필요한 자료. P와 s로 수직 경로의 방향을 정한다.
q는 바깥 호의 감쇠율에 맞추어 선택하는 양의 상수다. -/
structure Arc (k : ℕ) (L : ℝ) (c : ℕ → ℂ) (A H : ℝ) where
  P : ℂ
  s : ℝ
  q : ℝ
  b : ℝ
  B : ℝ
  K : ℝ → ℂ
  radius : Radius L P s
  pos : 0 < q
  cap : q * (‖(L:ℂ)*P‖ * s^2) ≤ b
  size : ∑ j ∈ Finset.range k, ‖c j‖ * |P.im|^j ≤ B
  scale : B + |L| * (|P.im| + ‖(P.re:ℂ)‖) * B ≤ A
  outer : ∀ z ∈ wedge P ((L:ℂ)*P) s, ‖z-P‖ = |s| →
    ‖defect k P.re c L z‖ ≤ A / Real.exp (k * b)
  continuous : ContinuousOn K (Icc 0 1)
  kernel : ∀ t ∈ Icc (0:ℝ) 1, ‖K t‖ ≤ H * q * ((L:ℂ)*P).re * s^2 * t^2

variable {k : ℕ} {L A H : ℝ} {c : ℕ → ℂ}

def Arc.residue (a : Arc k L c A H) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, a.K t * defect k a.P.re c L (line a.P a.s t)

def Arc.data (a : Arc k L c A H) : SectorData k A H where
  U := wedge a.P ((L:ℂ)*a.P) a.s
  J := defect k a.P.re c L
  W z := (a.q:ℂ) * barrier a.P ((L:ℂ)*a.P) z
  path := line a.P a.s
  kernel := a.K
  b := a.b
  bounded := bounded_wedge _ _ _
  holJ := (defect_diff _ _ _ _).diffContOnCl
  holW := Differentiable.diffContOnCl (by unfold barrier; fun_prop)
  edge := by
    intro z hz
    let d := (L:ℂ)*a.P
    have h : z ∈ wedge a.P d a.s :=
      (closed_wedge a.P d a.s).closure_eq ▸ frontier_subset_closure hz
    have hs : a.s ≠ 0 := by
      intro h'
      have he := a.radius.inward
      simp [h'] at he
    have he : ((a.q:ℂ)*barrier a.P d z).re = a.q*(barrier a.P d z).re := by
      simp [Complex.mul_re]
    rw [he]
    rcases edge_or_arc a.radius.positive hs hz with hw | hw
    · obtain ⟨h1,h2⟩ := overlap a.radius h
      exact Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos a.pos.le hw,
        (defect_bound h1 h2 a.size).trans a.scale⟩
    · exact Or.inr ⟨(mul_le_mul_of_nonneg_left (weight_cap h) a.pos.le).trans a.cap,
        a.outer z h hw⟩
  inside := fun t ht => subset_closure (line_inside a.P _ a.radius.positive ht)
  kernel_bound := by
    intro t ht
    apply (a.kernel t ht).trans
    rw [Complex.mul_re (a.q:ℂ) (barrier _ _ _), Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, line_weight]
    exact le_of_eq (by ring)
  int := by
    apply ContinuousOn.integrableOn_Icc
    apply a.continuous.mul
    exact ((defect_diff _ _ _ _).continuous.comp
      (show Continuous (line a.P a.s) by unfold line; fun_prop)).continuousOn

theorem residue_bound (a : Arc k L c A H) (hk : 0 < k) (hH : 0 ≤ H) :
    ‖a.residue‖ ≤ H * A / k :=
  sector_integral a.data hk hH

end TetrationEnergy.Sector
