import TetrationEnergy.Single.Rate.Estimates.CompactDisk
import TetrationEnergy.Single.Rate.Estimates.CompactPlane

/-!
# Vanishing of the rescaled differences

For a sequence of glued data with bounded weighted energies, every
common disk limit descends to a field vanishing at zero. The quotient
argument forces that field to be zero. No bound on the scale factors
themselves is used.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric
variable {L T d κ u δ : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}

def VanishDifferences (L κ : ℝ) (X H : ℂ → ℂ) {φ : ℕ → ℕ}
    (v : ∀ i, Data (φ i)) (c : ℕ → ℝ) : Prop :=
  TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).A z - H z))
    0 atTop (X '' disk ∪ (image L X '' disk ∩ tube κ)) ∧
  TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).B z - H z))
    0 atTop (image L X '' disk ∪ (X '' disk ∩ tube κ))

theorem extract_vanishing_of_tail (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (v : ∀ i, Data (φ i)) (hg : ∀ i, (v i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) {B : ℝ}
    (hn : ∀ᶠ i in atTop, c i * gauge L T X S (φ i) (v i) ≤ B)
    (hz : TailBound κ v c) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      VanishDifferences L κ X H (φ := φ ∘ ψ) (fun i => v (ψ i)) (c ∘ ψ) := by
  have ht := h.inside.diskTrace hL
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  obtain ⟨ψ,F,hψ,_,ha,hb,hf⟩ := montel_subseq h.inside hL hs hφ v hg c hp hn
  obtain ⟨G,he,ha',hb',htA,htB⟩ := plane_field h.radius hL hx hs
    (subset_closure.trans h.margin) (hφ.comp hψ.tendsto_atTop) (v := fun j => v (ψ j))
    (c := c ∘ ψ) (fun j => hp (ψ j)) (hz.subseq hψ.tendsto_atTop) ha hb
  have h₀ : G 0 = 0 := by
    have hm : (0:ℂ) ∈ X '' disk := ⟨0,mem_ball_self zero_lt_one,h.inside.center⟩
    apply tendsto_nhds_unique (htA.tendsto_at (Or.inl hm))
    simp [Data.A,hs.normalized]
  have heq := zero_of_disk_growth h.quotient hL hx h.inside.center he hf ha' hb' h₀
  refine ⟨ψ,hψ,htA.congr_right (heq.mono ?_),htB.congr_right (heq.mono ?_)⟩
  · exact union_subset_union_right _ inter_subset_left
  rintro z (hz|hz)
  · exact Or.inr hz
  exact Or.inl hz.1

theorem extract_vanishing_of_bounds (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (v : ∀ i, Data (φ i)) (hg : ∀ i, (v i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) {B B' : ℝ}
    (hn : ∀ᶠ i in atTop, c i * gauge L T X S (φ i) (v i) ≤ B)
    (hz : ∀ᶠ i in atTop, c i * (κ^(φ i+1) * ‖(v i).tail‖) ≤ B') :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      VanishDifferences L κ X H (φ := φ ∘ ψ) (fun i => v (ψ i)) (c ∘ ψ) :=
  extract_vanishing_of_tail h hL hs hφ v hg c hp hn (TailBound.of_bound hp hz)

/-- The normalization used in the contradiction proof of stability. -/
theorem extract_vanishing (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (v : ∀ i, Data (φ i)) (hg : ∀ i, (v i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i)
    (hn : ∀ i, c i * gauge L T X S (φ i) (v i) = 1)
    (hz : Tendsto (fun i => c i * (κ^(φ i+1) * ‖(v i).tail‖)) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      TendstoLocallyUniformlyOn (fun i z => (c (ψ i):ℂ)*((v (ψ i)).A z - H z))
        0 atTop (X '' disk ∪ (image L X '' disk ∩ tube κ)) ∧
      TendstoLocallyUniformlyOn (fun i z => (c (ψ i):ℂ)*((v (ψ i)).B z - H z))
        0 atTop (image L X '' disk ∪ (X '' disk ∩ tube κ)) :=
  extract_vanishing_of_bounds h hL hs hφ v hg c hp
    (Eventually.of_forall fun i => (hn i).le)
    ((hz.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hi => hi.le)

private theorem locallyUniform_of_subseq {s : Set ℂ} {A : ℕ → ℂ → ℂ}
    (hs : IsOpen s) (he : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ μ : ℕ → ℕ, TendstoLocallyUniformlyOn (fun i => A (ψ (μ i))) 0 atTop s) :
    TendstoLocallyUniformlyOn A 0 atTop s := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mpr
  intro K hK hK'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hf
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  obtain ⟨μ,hμ⟩ := he ψ hψ
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK').mp (hμ.mono hK)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  exact hbad (μ i) hi

/-- Applying the extraction to every subsequence yields convergence
of the full sequence on both enlarged chart images. -/
theorem vanishing_of_tail (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (v : ∀ i, Data (φ i)) (hg : ∀ i, (v i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) {B : ℝ}
    (hn : ∀ᶠ i in atTop, c i * gauge L T X S (φ i) (v i) ≤ B)
    (hz : TailBound κ v c) : VanishDifferences L κ X H v c := by
  have ht := h.inside.diskTrace hL
  have hx : Regular X := ⟨ht.1,ht.2.2.1⟩
  have hy := hx.exp_image hL
  have he (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :=
    extract_vanishing_of_tail h hL hs (hφ.comp hψ.tendsto_atTop) (fun i => v (ψ i))
      (fun i => hg (ψ i)) (c ∘ ψ) (fun i => hp (ψ i))
      (hψ.tendsto_atTop.eventually hn) (hz.subseq hψ.tendsto_atTop)
  constructor
  · apply locallyUniform_of_subseq (hx.open_image.union (hy.open_image.inter (tube_open κ)))
    intro ψ hψ
    obtain ⟨μ,_,hμ⟩ := he ψ hψ
    exact ⟨μ,hμ.1⟩
  apply locallyUniform_of_subseq (hy.open_image.union (hx.open_image.inter (tube_open κ)))
  intro ψ hψ
  obtain ⟨μ,_,hμ⟩ := he ψ hψ
  exact ⟨μ,hμ.2⟩

theorem vanishing_of_bounds (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (v : ∀ i, Data (φ i)) (hg : ∀ i, (v i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) {B B' : ℝ}
    (hn : ∀ᶠ i in atTop, c i * gauge L T X S (φ i) (v i) ≤ B)
    (hz : ∀ᶠ i in atTop, c i * (κ^(φ i+1) * ‖(v i).tail‖) ≤ B') :
    VanishDifferences L κ X H v c :=
  vanishing_of_tail h hL hs hφ v hg c hp hn (TailBound.of_bound hp hz)

end TetrationEnergy.Single.Rate
