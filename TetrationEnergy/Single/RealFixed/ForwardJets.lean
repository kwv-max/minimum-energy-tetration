import TetrationEnergy.Single.RealFixed.Iterate
import TetrationEnergy.Single.RealFixed.Composition

/-! All nonnegative iterates share one derivative estimate, including the joining heights. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set Filter Rate
variable {L h : ℝ} {t : ℝ → ℝ} {T : ℕ → ℝ → ℝ} {j : ℕ}

theorem seed_image (h : HeightSeed t) : MapsTo t (Icc (-1) 0) (Icc 0 1) :=
  fun _ hx => ⟨h.neg_one.symm.trans_le
    (h.strict.monotoneOn (by norm_num) hx hx.1),
    (h.strict.monotoneOn hx (by norm_num) hx.2).trans_eq h.zero⟩

theorem offset_mem {m : ℕ} (hh : h ∈ Icc ((m:ℝ)-1) m) : h-m ∈ Icc (-1:ℝ) 0 :=
  ⟨by linarith only [hh.1],sub_nonpos.mpr hh.2⟩

theorem positive_shift (hs : HeightSeed t)
    (hc : ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ j t x)
    (hd : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (m : ℕ) (hh : h ∈ Icc ((m:ℝ)-1) m) :
    iteratedDeriv j (heightExtension L t) h =
    iteratedDeriv j ((step L)^[m] ∘ t) (h-m) := by
  have he : EqOn (heightExtension L t)
      (fun z : ℝ => ((step L)^[m] ∘ t) (z-m)) (Icc ((m:ℝ)-1) m) :=
    fun _ hz => heightExtension_forward L hs.neg_one hs.zero m hz
  have hm : UniqueDiffOn ℝ (Icc ((m:ℝ)-1) m) := uniqueDiffOn_Icc (by linarith)
  have h₁ := iteratedDeriv_eqOn_of_contDiffAt he hm (j:=j)
    (fun y hy => hd y (by rw [mem_Ioi]; linarith only [hy.1,Nat.cast_nonneg (α:=ℝ) m]))
    (fun y hy => ((iter_analytic L m _ trivial).contDiffAt.comp _ (hc _ (offset_mem hy))).comp
      (f:=fun z : ℝ => z-m) y (by fun_prop)) hh
  rwa [iteratedDeriv_comp_sub_const] at h₁

variable (p : Param L)
include p in
theorem Param.positive_rate (hs : HeightSeed t)
    (hS : ∀ᶠ n in atTop, HeightSeed (T n)) (ht : AllRates 1 T t (Icc (-1) 0))
    (hd : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hD : ∀ᶠ n in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T n)) x) :
    UniformRate 1 (fun n => iteratedDeriv j (heightExtension L (T n)))
      (iteratedDeriv j (heightExtension L t)) (Ici (-1)) := by
  let ι := ℕ × ↥(Icc (-1:ℝ) 0)
  let x : ι → ℝ := fun i => i.2.1
  let F : ι → ℝ → ℝ := fun i => (step L)^[i.1]
  have hm : ∀ i, x i ∈ Icc (-1:ℝ) 0 := fun i => i.2.2
  have hF : ∀ i, AnalyticOnNhd ℝ (F i) (Icc 0 1) :=
    fun i => (iter_analytic L i.1).mono (Set.subset_univ _)
  have hb (l : ℕ) : ∃ B > (0:ℝ), ∀ i, ∀ y ∈ Icc (0:ℝ) 1, |iteratedDeriv l (F i) y| ≤ B := by
    obtain ⟨B,hB,h⟩ := p.iter_bounds l
    exact ⟨B,hB,fun i => h i.1⟩
  have hc : ∀ y ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ j t y :=
    fun _ hy => ((ht j).limit _ hy).contDiffAt
  obtain ⟨C,hC,hc'⟩ := Controlled.comp (v:=T) (w:=t) (x:=x) hF hb
    (hS.mono fun _ hn i => seed_image hn (hm i)) (fun i => seed_image hs (hm i))
    (Controlled.of_compact hm ht isCompact_Icc) j
    ((ht j).regular.mono fun _ hn i => hn _ (hm i)) (fun i => hc _ (hm i))
  refine ⟨C,hC,?_⟩
  filter_upwards [hS,hD,(ht j).regular,hc'] with n hn hd' hn' h' y hy
  have hy' := height_cell (mem_Ici.mp hy)
  rw [positive_shift hn hn' hd' _ hy',positive_shift hs hc hd _ hy']
  exact (h' (⌈y⌉₊,⟨_,offset_mem hy'⟩)).2.2

end TetrationEnergy.Single.RealFixed
