import TetrationEnergy.Single.Rate.Estimates.CompactFields

/-!
# Common normal limit for differences on the disk

The order estimate uses cancellation of the reference profile before
taking any limits. The rescalings may be unbounded.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology
variable {L T d : ℝ} {X H S : ℂ → ℂ} {n : ℕ}

/-- The two subtracted fields still agree through order n. -/
theorem scaled_order (h : DiskGeometry T d X) (hL : 0 < L) (S : ℂ → ℂ)
    (v : Data n) (hg : v.Glued L) (c : ℂ) :
    ↑(n+1 : ℕ) ≤ analyticOrderAt
      ((fun z => c * first X S v z) - (fun z => c * second L X S v z)) 0 := by
  have he : (fun z => c * first X S v z) - (fun z => c * second L X S v z) =
      (fun z => c * pull v.A X z) - (fun z => c * pull v.B (image L X) z) := by
    funext z
    simp only [Pi.sub_apply,first,second,mul_sub,sub_sub_sub_cancel_right]
  rw [he]
  exact (h.diskTrace hL).scaled_order hL v hg c

theorem montel_subseq (h : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ∀ i, Data (φ i))
    (hg : ∀ i, (v i).Glued L) (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) {B : ℝ}
    (hb : ∀ᶠ i in atTop, c i * gauge L T X S (φ i) (v i) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ f disk ∧
      TendstoLocallyUniformlyOn (fun j z => (c (ψ j):ℂ) * first X S (v (ψ j)) z)
        f atTop disk ∧
      TendstoLocallyUniformlyOn (fun j z => (c (ψ j):ℂ) * second L X S (v (ψ j)) z)
        f atTop disk ∧ DiskGrowth T B f := by
  let F := fun i z => (c i:ℂ) * first X S (v i) z
  let G := fun i z => (c i:ℂ) * second L X S (v i) z
  have hF (i : ℕ) : DifferentiableOn ℂ (F i) disk :=
    (differentiableOn_const _).mul (fields_differentiable h hL hs (v i)).1
  have hG (i : ℕ) : DifferentiableOn ℂ (G i) disk :=
    (differentiableOn_const _).mul (fields_differentiable h hL hs (v i)).2
  have he : ∀ᶠ i in atTop, DiskGrowth T B (F i) ∧ DiskGrowth T B (G i) := by
    filter_upwards [hb] with i hi
    obtain ⟨hA,hB⟩ := fields_growth h hL hs (v i)
    have hn : 0 ≤ gauge L T X S (φ i) (v i) := Real.sqrt_nonneg _
    exact ⟨hA.scale (hp i).le hn hi,hB.scale (hp i).le hn hi⟩
  have ho (m : ℕ) : ∀ᶠ i in atTop, ↑m ≤ analyticOrderAt (F i - G i) 0 := by
    filter_upwards [hφ.eventually (eventually_ge_atTop m)] with i hi
    refine le_trans ?_ (scaled_order h hL S (v i) (hg i) (c i))
    exact ENat.coe_le_coe.mpr (hi.trans (Nat.le_succ _))
  obtain ⟨ψ,f,hψ,hd,hA,hB⟩ := montel_common_subseq zero_lt_one hF hG
    (BoundedOnCompacts.of_growth hF (he.mono fun _ ht => ht.1))
    (BoundedOnCompacts.of_growth hG (he.mono fun _ ht => ht.2)) ho
  exact ⟨ψ,f,hψ,hd,hA,hB,DiskGrowth.of_limit hA
    (hψ.tendsto_atTop.eventually (he.mono fun _ ht => ht.1))⟩

end TetrationEnergy.Single.Rate
