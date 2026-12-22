import TetrationEnergy.Single.Sobolev.SobolevFTC

/-! Normalized H^(n+1)([0,1]). A weak derivative tuple determines the function
because its left trace is prescribed. The equivalence below also gives a
formulation as a subtype of L², with no choice of representatives in its data. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

@[ext] structure Sobolev (n : ℕ) where
  rows : Space (n+1)
  weak : Weak rows

namespace Sobolev
variable {n i : ℕ} {x : ℝ}

/-- Membership of an L² function in H^(n+1) with left trace equal to one.
All derivative conditions here are the weak identities against C¹ tests. -/
def Normalized (n : ℕ) (f : H) : Prop :=
  ∃ v : Space (n+1), WeakStep f (entry (n+1) 0 v) ∧ Weak v ∧
    ⟪oneH, f⟫ + ⟪K 0, entry (n+1) 0 v⟫ = 1

def row (u : Sobolev n) (i : ℕ) := entry (n+1) i u.rows

def function (u : Sobolev n) : H := integrated 1 (u.row 0)

def value (u : Sobolev n) := primitive u.rows

def jet (u : Sobolev n) (i : ℕ) (x : ℝ) := jetValue u.rows x i

theorem normalized (u : Sobolev n) : Normalized n u.function :=
  ⟨u.rows, integrated_weak 1 (u.row 0), u.weak, integrated_trace 1 (u.row 0)⟩

theorem weak_first (u : Sobolev n) : WeakStep u.function (u.row 0) :=
  integrated_weak _ _

theorem weak_next (u : Sobolev n) (hi : i < n) : WeakStep (u.row i) (u.row (i+1)) :=
  fun q => u.weak i (by omega) q

theorem rows_ext {u v : Sobolev n} (h : ∀ i ≤ n, u.row i = v.row i) : u = v := by
  apply Sobolev.ext
  ext i : 1
  have hi := h i.val (by omega)
  rw [row, row, entry, dif_pos i.isLt] at hi
  exact hi

theorem function_injective : Function.Injective (function (n := n)) := by
  intro u v h
  apply rows_ext
  intro i hi
  induction i with
  | zero =>
    have hu := u.weak_first
    rw [h] at hu
    exact weakStep_unique hu v.weak_first
  | succ i ih =>
    have hu := u.weak_next (show i < n by omega)
    rw [ih (by omega)] at hu
    exact weakStep_unique hu (v.weak_next (by omega))

theorem normalized_iff (f : H) : Normalized n f ↔ ∃ u : Sobolev n, u.function = f := by
  constructor
  · rintro ⟨v,h,hv,h₀⟩
    obtain ⟨c,rfl⟩ := (weakStep_iff _ _).mp h
    rw [integrated_trace] at h₀
    subst c
    exact ⟨⟨v,hv⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact u.normalized

def equivFunction (n : ℕ) : Sobolev n ≃ {f : H // Normalized n f} :=
  Equiv.ofBijective (fun u => ⟨u.function,u.normalized⟩)
    ⟨fun _ _ h => function_injective (congrArg Subtype.val h),
     fun f => by
       obtain ⟨u,hu⟩ := (normalized_iff f.val).mp f.property
       exact ⟨u,Subtype.ext hu⟩⟩

@[simp] theorem value_zero (u : Sobolev n) : u.value 0 = 1 := by simp [value,primitive]
@[simp] theorem jet_zero (u : Sobolev n) : u.jet 0 = u.value := rfl

theorem jet_eq (u : Sobolev n) (hi : i ≤ n) :
    EqOn (u.jet i) (anti (u.jet i 0) (u.row i)) (Icc 0 1) :=
  fun _ hx => jet_anti u.weak (Nat.lt_succ_of_le hi) hx

theorem jet_continuous (u : Sobolev n) (hi : i ≤ n) :
    ContinuousOn (u.jet i) (Icc 0 1) :=
  (anti_continuous _ _).congr (u.jet_eq hi)

theorem function_ae (u : Sobolev n) : ⇑u.function =ᵐ[μ] u.value := by
  have h := u.jet_eq (Nat.zero_le n)
  rw [jet_zero,value_zero] at h
  filter_upwards [ae_restrict_mem measurableSet_Icc,integrated_ae 1 (u.row 0)] with x hx he
  exact he.trans (h hx).symm

theorem row_integrated (u : Sobolev n) (hi : i < n) :
    u.row i = integrated (u.jet (i+1) 0) (u.row (i+1)) :=
  entry_integrated u.weak (Nat.succ_lt_succ hi)

theorem row_ae (u : Sobolev n) (hi : i < n) : ⇑(u.row i) =ᵐ[μ] u.jet (i+1) := by
  rw [row_integrated u hi]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    integrated_ae (u.jet (i+1) 0) (u.row (i+1))] with x hx he
  exact he.trans (u.jet_eq hi hx).symm

theorem jet_deriv_ae (u : Sobolev n) (hi : i ≤ n) :
    ∀ᵐ x ∂μ, HasDerivAt (u.jet i) (u.row i x) x := by
  filter_upwards [ae_inside,anti_deriv (u.jet i 0) (u.row i)] with x hx he
  apply he.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact u.jet_eq hi hy

theorem jet_deriv (u : Sobolev n) (hi : i < n) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (u.jet i) (u.jet (i+1) x) (Icc 0 1) x := by
  have hc := u.jet_continuous hi
  have hmem : Fact (x ∈ Icc (0:ℝ) 1) := ⟨hx⟩
  have h : HasDerivWithinAt
      (fun t => ∫ y in (0:ℝ)..t, u.jet (i+1) y) (u.jet (i+1) x) (Icc 0 1) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)
  have he : EqOn (u.jet i) (fun t => u.jet i 0 + ∫ y in (0:ℝ)..t, u.jet (i+1) y) (Icc 0 1) := by
    intro t ht
    dsimp only
    rw [u.jet_eq hi.le ht,anti,intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right ht.2) (u.row_ae hi))
  exact (h.const_add (u.jet i 0)).congr he (he hx)

theorem derivWithin_eq_jet (u : Sobolev n) (hi : i ≤ n) :
    EqOn (iteratedDerivWithin i u.value (Icc 0 1)) (u.jet i) (Icc 0 1) := by
  induction i with
  | zero => simp [EqOn]
  | succ i ih =>
    intro x hx
    rw [iteratedDerivWithin_succ]
    exact ((u.jet_deriv hi hx).congr (ih (by omega)) (ih (by omega) hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)

theorem deriv_eq_jet (u : Sobolev n) (hi : i ≤ n) :
    EqOn (iteratedDeriv i u.value) (u.jet i) (Ioo 0 1) := by
  induction i with
  | zero => simp [EqOn]
  | succ i ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have h := (u.jet_deriv hi (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    apply HasDerivAt.deriv (h.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ih (by omega) hy

theorem deriv_ae (u : Sobolev n) (hi : i ≤ n) :
    iteratedDeriv (i+1) u.value =ᵐ[μ] ⇑(u.row i) := by
  filter_upwards [ae_inside,u.jet_deriv_ae hi] with x hx he
  rw [iteratedDeriv_succ]
  apply HasDerivAt.deriv (he.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact u.deriv_eq_jet hi hy

theorem contDiff (u : Sobolev n) : ContDiffOn ℝ n u.value (Icc 0 1) := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc zero_lt_one)).mpr
  refine ⟨fun j hj => (u.jet_continuous hj).congr (u.derivWithin_eq_jet hj), ?_⟩
  intro j hj t ht
  exact ((u.jet_deriv hj ht).congr (u.derivWithin_eq_jet hj.le)
    (u.derivWithin_eq_jet hj.le ht)).differentiableWithinAt

lemma ac_congr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1))
    (hg : AbsolutelyContinuousOnInterval g 0 1) : AbsolutelyContinuousOnInterval f 0 1 := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := hg ε hε
  refine ⟨δ,hδ,fun E hE he => lt_of_eq_of_lt ?_ (hg E hE he)⟩
  apply Finset.sum_congr rfl
  intro j hj
  have h₁ := hE.1 j hj
  rw [uIcc_of_le zero_le_one] at h₁
  rw [h h₁.1,h h₁.2]

theorem derivWithin_ac (u : Sobolev n) (hi : i ≤ n) :
    AbsolutelyContinuousOnInterval (iteratedDerivWithin i u.value (Icc 0 1)) 0 1 :=
  ac_congr ((u.derivWithin_eq_jet hi).trans (u.jet_eq hi)) (anti_ac _ _)

end Sobolev
end TetrationEnergy.Single
