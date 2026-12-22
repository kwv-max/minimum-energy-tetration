import TetrationEnergy.Seam

/-! 원통 좌표의 두 단순극을 동시에 제거한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Jets Filter Topology

structure Abel where
  w : ℂ → ℂ
  D : ℂ → ℂ

def gap (v a b : ℂ) := v * ((v-a)⁻¹ - (v-b)⁻¹)

def Abel.density (A : Abel) (x y z : ℂ) :=
  (A.D x)⁻¹ * A.D z ^ 2 * gap (A.w z) (A.w y) (A.w 1)


/-- 원통 좌표가 두 극의 값을 영역 안에서 각각 한 번만 취한다. -/
structure Poles (A : Abel) (U : Set ℂ) (x y : ℂ) : Prop where
  yIn : y ∈ interior U
  oneIn : (1:ℂ) ∈ interior U
  dw : DifferentiableOn ℂ A.w (interior U)
  dD : DifferentiableOn ℂ A.D (interior U)
  simple : ∀ v ∈ ({y,1} : Set ℂ), A.w v ≠ 0 ∧ A.D v ≠ 0 ∧
    deriv A.w v = 2 * (Real.pi:ℂ) * Complex.I * A.D v * A.w v ∧
    ∀ z ∈ U, z ≠ v → A.w z ≠ A.w v
  cont : ∀ z ∈ U, z ≠ y → z ≠ 1 → ContinuousWithinAt (A.density x y) U z

variable {A : Abel} {S U : Set ℂ} {x y : ℂ}

/-- 두 영점을 나누어 없앤 뒤 남는 함수. 양 끝에서는 밀도의 연속성만 사용한다. -/
def Abel.aux (A : Abel) (x y z : ℂ) :=
  (A.D x)⁻¹ * A.D z ^ 2 * A.w z * (A.w y - A.w 1) /
    ((y-1) * dslope A.w y z * dslope A.w 1 z)

lemma Poles.nonzero (h : Poles A U x y) {v z : ℂ} (hv : v ∈ ({y,1} : Set ℂ)) (hz : z ∈ U) :
    dslope A.w v z ≠ 0 := by
  obtain ⟨hw,hd,he,hsep⟩ := h.simple v hv
  by_cases h : z = v
  · subst z
    rw [dslope_same,he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast
      (show (2:ℝ)*Real.pi ≠ 0 by positivity)) Complex.I_ne_zero) hd) hw
  rw [dslope_of_ne _ h,slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr (hsep z hz h)) (sub_ne_zero.mpr h)

theorem Poles.aux_diff (h : Poles A U x y) (hne : y ≠ 1) :
    DifferentiableOn ℂ (A.aux x y) (interior U) := by
  have h₁ := (Complex.differentiableOn_dslope
    (isOpen_interior.mem_nhds h.yIn)).mpr h.dw
  have h₂ := (Complex.differentiableOn_dslope
    (isOpen_interior.mem_nhds h.oneIn)).mpr h.dw
  exact ((((differentiableOn_const _).mul (h.dD.pow 2)).mul h.dw).mul
    (differentiableOn_const _)).div (((differentiableOn_const _).mul h₁).mul h₂)
    (fun z hz => mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne)
      (h.nonzero (by simp) (interior_subset hz))) (h.nonzero (by simp) (interior_subset hz)))

lemma Poles.aux_eq (h : Poles A U x y) (hne : y ≠ 1)
    {z : ℂ} (hz : z ∈ U) (hy : z ≠ y) (h1 : z ≠ 1) :
    A.aux x y z = A.density x y z * (z-y) * (z-1) / (y-1) := by
  have ha := (h.simple y (by simp)).2.2.2 z hz hy
  have hb := (h.simple 1 (by simp)).2.2.2 z hz h1
  rw [Abel.aux,dslope_of_ne _ hy,dslope_of_ne _ h1,slope_def_field,slope_def_field,
    Abel.density,gap]
  field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr h1,
    sub_ne_zero.mpr hy,sub_ne_zero.mpr hne]
  ring

lemma Poles.aux_cont (h : Poles A U x y) (hne : y ≠ 1) :
    ContinuousOn (A.aux x y) U := by
  intro z hz
  by_cases hi : z ∈ interior U
  · exact ((h.aux_diff hne).differentiableAt
      (isOpen_interior.mem_nhds hi)).continuousAt.continuousWithinAt
  have hy := ne_of_mem_of_not_mem h.yIn hi |>.symm
  have h1 := ne_of_mem_of_not_mem h.oneIn hi |>.symm
  have hc : ContinuousWithinAt (fun w => A.density x y w * (w-y) * (w-1) / (y-1)) U z :=
    (((h.cont z hz hy h1).mul (continuousWithinAt_id.sub continuousWithinAt_const)).mul
      (continuousWithinAt_id.sub continuousWithinAt_const)).div_const _
  apply hc.congr_of_eventuallyEq _ (h.aux_eq hne hz hy h1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hy),
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h1)] with w hw ha hb
  exact h.aux_eq hne hw ha hb

theorem Poles.cleared (h : Poles A U x y) (hs : S ⊆ U) (hy : y ∉ S) (h1 : (1:ℂ) ∉ S) :
    Cleared S U (A.density x y) y ((A.D x)⁻¹ * A.D y) ((A.D x)⁻¹ * A.D 1) := by
  by_cases he : y = 1
  · subst y
    exact Or.inl ⟨rfl,rfl,fun z _ => by simp [Abel.density,gap]⟩
  obtain ⟨hy₁,hy₂,hy₃,_⟩ := h.simple y (by simp)
  obtain ⟨h₁,h₂,h₃,hs'⟩ := h.simple 1 (by simp)
  have hsep := hs' y (interior_subset h.yIn) he
  have pi0 : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine Or.inr ⟨h.yIn,h.oneIn,A.aux x y,h.aux_cont he,h.aux_diff he,?_,?_,?_⟩
  · rw [Abel.aux,dslope_same,hy₃,dslope_of_ne _ he,slope_def_field,normC]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr hsep,Complex.I_ne_zero]
  · rw [Abel.aux,dslope_same,h₃,dslope_of_ne _ (Ne.symm he),slope_def_field,normC,
      ← neg_sub y 1, ← neg_sub (A.w y) (A.w 1)]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr hsep,Complex.I_ne_zero]
  intro z hz
  rw [h.aux_eq he (hs hz) (ne_of_mem_of_not_mem hz hy) (ne_of_mem_of_not_mem hz h1),
    mul_div_cancel₀ _ (sub_ne_zero.mpr he)]

end TetrationEnergy.Seam
