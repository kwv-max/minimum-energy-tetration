import TetrationEnergy.RealScale
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! 스케일에 따른 에너지의 양쪽 비교와 힐베르트 공간에서의 존재 정리. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.RealScale
open Set
variable (M : RealMultiOrderModel ℝ)

def scaledSum (k : ℕ) (v : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ Finset.range k, (↑(i+1) : ℝ)^4 * (v i * (r⁻¹)^(i+1))^2

theorem comparison (k : ℕ) (v : ℕ → ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    r^2 * scaledSum k v r ≥ s^2 * scaledSum k v s ∧
    (r^k)^2 * scaledSum k v r ≤ (s^k)^2 * scaledSum k v s := by
  have hs := hr.trans_le hrs
  unfold scaledSum
  have ident (t : ℝ) (ht : 0 < t) (i : ℕ) (u : ℝ) :
      t^2 * ((↑(i+1) : ℝ)^4 * (u * t⁻¹ ^ (i+1))^2) =
      (↑(i+1) : ℝ)^4 * (u * t⁻¹ ^ i)^2 := by
    rw [pow_succ t⁻¹ i]
    field_simp
  have ident' (t : ℝ) (ht : 0 < t) (i : ℕ) (hi : i+1 ≤ k) (u : ℝ) :
      (t^k)^2 * ((↑(i+1) : ℝ)^4 * (u * t⁻¹ ^ (i+1))^2) =
      (↑(i+1) : ℝ)^4 * u^2 * (t ^ (k-(i+1)))^2 := by
    rw [pow_sub₀ _ ht.ne' hi, inv_pow]
    ring
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [ident s hs, ident r hr, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hrs) _) _)
      (sq_nonneg _)) (by positivity)
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i+1 ≤ k := Finset.mem_range.mp hi
    rw [ident' r hr i hi', ident' s hs i hi']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ hr.le hrs _) _) (by positivity)

theorem scale_compare (k : ℕ) (g : M.Fn) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    r^2 * M.quadEnergy k r g ≥ s^2 * M.quadEnergy k s g ∧
    (r^k)^2 * M.quadEnergy k r g ≤ (s^k)^2 * M.quadEnergy k s g := by
  rw [quadEnergy_eq, quadEnergy_eq]
  exact comparison k (fun i => M.derivNorm g (i+1)) hr hrs

/-- 가중 미분 자료의 상이 닫힌 볼록집합이며 영벡터를 제외한다는 충분조건. -/
structure HilbertImage (k : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  J : ℝ → M.Fn → E
  energy : ∀ r : ℝ, 0 < r → ∀ g, M.admissible k g → M.quadEnergy k r g = ‖J r g‖ ^ 2
  closed : ∀ r : ℝ, 0 < r → IsClosed (J r '' {g | M.admissible k g})
  convex : ∀ r : ℝ, 0 < r → Convex ℝ (J r '' {g | M.admissible k g})
  nonzero : ∀ g, M.admissible k g → J 1 g ≠ 0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ}

theorem fixed_minimum (D : HilbertImage M k E) {r : ℝ} (hr : 0 < r) :
    ∃ g, M.admissible k g ∧ ∀ h, M.admissible k h → M.quadEnergy k r g ≤ M.quadEnergy k r h := by
  let K := D.J r '' {g | M.admissible k g}
  have hn : K.Nonempty := ⟨_, M.kneser, M.kneser_admissible k, rfl⟩
  obtain ⟨_, ⟨g,hg,rfl⟩, he⟩ := exists_norm_eq_iInf_of_complete_convex hn
    (D.closed r hr).isComplete (D.convex r hr) 0
  refine ⟨g, hg, fun h hh => ?_⟩
  rw [D.energy r hr g hg, D.energy r hr h hh]
  have he' := he.trans_le (ciInf_le (show BddBelow (range (fun w : K => ‖(0:E) - w.val‖)) from
    ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩) (⟨D.J r h,h,hh,rfl⟩ : K))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa using he'

/-- 1에서 양의 최솟값을 얻고, 스케일 하한에서 닫힘을 양쪽 비교로 증명한다. -/
theorem attain_scale {F : Type} (S₀ : Set F) (Q : ℝ → F → ℝ) (hk : 3 ≤ k)
    (fixed : ∀ {r : ℝ}, 0 < r → ∃ g ∈ S₀, ∀ h ∈ S₀, Q r g ≤ Q r h)
    (pos : ∀ u ∈ S₀, 0 < Q 1 u)
    (nn : ∀ s : ℝ, 0 < s → ∀ g ∈ S₀, 0 ≤ Q s g)
    (comp : ∀ g, ∀ {r s : ℝ}, 0 < r → r ≤ s →
      r^2 * Q r g ≥ s^2 * Q s g ∧ (r^k)^2 * Q r g ≤ (s^k)^2 * Q s g) :
    ∃ r g, (0 < r ∧ g ∈ S₀ ∧ Q r g ≤ (Real.log k)^2) ∧
      ∀ s h, (0 < s ∧ h ∈ S₀ ∧ Q s h ≤ (Real.log k)^2) → r ≤ s := by
  let L := (Real.log (k : ℝ)) ^ 2
  have hl : 0 < L := pow_pos (Real.log_pos (by exact_mod_cast (show 1 < k by omega))) _
  obtain ⟨u, hu, hmu⟩ := fixed zero_lt_one
  let q := Q 1 u
  have hq : 0 < q := pos u hu
  let S := {r : ℝ | ∃ g, 0 < r ∧ g ∈ S₀ ∧ Q r g ≤ L}
  have ne : S.Nonempty := by
    let s := max 1 (q / L)
    have hs : 1 ≤ s := le_max_left _ _
    have hs' := zero_lt_one.trans_le hs
    refine ⟨s, u, hs', hu, ?_⟩
    have h := (comp u zero_lt_one hs).1
    rw [one_pow, one_mul] at h
    have hsq : q ≤ s^2 * L := (div_le_iff₀ hl).mp
      ((le_max_right 1 (q / L)).trans (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0)))
    exact le_of_mul_le_mul_left (h.trans hsq) (pow_pos hs' 2)
  let r := sInf S
  have hr0 : 0 < r := by
    apply lt_of_lt_of_le (show 0 < min 1 (q / L) by positivity)
    apply le_csInf ne
    rintro s ⟨g, hs, hg, he⟩
    rcases le_total 1 s with h | h
    · exact (min_le_left _ _).trans h
    have hqg := (comp g hs h).1
    rw [one_pow, one_mul] at hqg
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ hl).mpr
    exact ((hmu g hg).trans hqg).trans
      (mul_le_mul (by nlinarith : s ^ 2 ≤ s) he (nn s hs g hg) hs.le)
  have bd : BddBelow S := ⟨0, by rintro s ⟨g,hg⟩; exact hg.1.le⟩
  obtain ⟨u', hu', hmu'⟩ := fixed hr0
  refine ⟨r, u', ⟨hr0, hu', ?_⟩, fun s g hf => csInf_le bd (show s ∈ S from ⟨g,hf⟩)⟩
  let T := {s : ℝ | (r^k)^2 * Q r u' ≤ (s^k)^2 * L}
  have closed : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have sub : S ⊆ T := by
    rintro s ⟨g,hg⟩
    have hrs : r ≤ s := csInf_le bd (show s ∈ S from ⟨g,hg⟩)
    exact (mul_le_mul_of_nonneg_left (hmu' g hg.2.1) (sq_nonneg _)).trans
      ((comp g hr0 hrs).2.trans (mul_le_mul_of_nonneg_left hg.2.2 (sq_nonneg _)))
  have ht : r ∈ T := closure_minimal sub closed (csInf_mem_closure ne bd)
  exact le_of_mul_le_mul_left ht (by positivity : 0 < (r^k)^2)

theorem exists_leastScale (D : HilbertImage M k E) (hk : 3 ≤ k) :
    ∃ r g, IsLeastScale M k r g := by
  exact attain_scale {g | M.admissible k g} (M.quadEnergy k) hk
    (fun hr => fixed_minimum M D hr)
    (fun u hu => by rw [D.energy 1 zero_lt_one u hu]; exact pow_pos (norm_pos_iff.mpr (D.nonzero u hu)) _)
    (fun s hs g hg => by rw [D.energy s hs g hg]; exact sq_nonneg _)
    (fun g {_ _} hr hs => scale_compare M k g hr hs)

end TetrationEnergy.RealScale
