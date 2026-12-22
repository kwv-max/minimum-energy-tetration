import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Convergence of real analytic functions and their ordinary derivatives
on arbitrary compact subsets of the real line, including endpoints.
The order-zero rules use continuous convergence at moving points. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology

def SmoothLimit (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  AnalyticOnNhd ℝ g s ∧ (∀ᶠ n in atTop, AnalyticOnNhd ℝ (f n) s) ∧
    ∀ j : ℕ, TendstoUniformlyOn (fun n => iteratedDeriv j (f n)) (iteratedDeriv j g) atTop s

namespace SmoothLimit
variable {K H : Set ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {j k : ℕ}

/-- The same conditions through order j. -/
def UpTo (j : ℕ) (v : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (K : Set ℝ) : Prop :=
  AnalyticOnNhd ℝ w K ∧ (∀ᶠ n in atTop, AnalyticOnNhd ℝ (v n) K) ∧
    ∀ k ≤ j, TendstoUniformlyOn (fun n => iteratedDeriv k (v n)) (iteratedDeriv k w) atTop K

theorem upTo (h : SmoothLimit v w K) (j : ℕ) : UpTo j v w K :=
  ⟨h.1,h.2.1,fun k _ => h.2.2 k⟩

theorem of_upTo (h : ∀ j, UpTo j v w K) : SmoothLimit v w K :=
  ⟨(h 0).1,(h 0).2.1,fun j => (h j).2.2 j le_rfl⟩

namespace UpTo

theorem mono (h : UpTo j v w K) (hk : k ≤ j) : UpTo k v w K :=
  ⟨h.1,h.2.1,fun i hi => h.2.2 i (hi.trans hk)⟩

theorem uniform (h : UpTo j v w K) : TendstoUniformlyOn v w atTop K := by
  simpa only [iteratedDeriv_zero] using h.2.2 0 (Nat.zero_le j)

theorem zero (ha : AnalyticOnNhd ℝ w K) (hb : ∀ᶠ n in atTop, AnalyticOnNhd ℝ (v n) K)
    (hv : TendstoUniformlyOn v w atTop K) : UpTo 0 v w K := by
  refine ⟨ha,hb,fun k hk => ?_⟩
  rw [Nat.eq_zero_of_le_zero hk]
  simpa only [iteratedDeriv_zero] using hv

theorem moving (h : UpTo j v w K) {x : ℝ} (hx : x ∈ K) :
    Tendsto (fun z : ℕ × ℝ => v z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (w x)) := by
  have hv : TendstoUniformlyOn (fun z : ℕ × ℝ => v z.1) w (atTop ×ˢ 𝓝[K] x) K :=
    fun s hs => tendsto_fst.eventually (h.uniform s hs)
  exact hv.tendsto_comp (h.1.continuousOn x hx) tendsto_snd

theorem of_moving (hK : IsCompact K) (ha : AnalyticOnNhd ℝ w K)
    (hb : ∀ᶠ n in atTop, AnalyticOnNhd ℝ (v n) K)
    (hv : ∀ x ∈ K, Tendsto (fun z : ℕ × ℝ => v z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (w x))) :
    UpTo 0 v w K := by
  apply zero ha hb
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have he : Tendsto (fun z : ℕ × ℝ => w z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (w x)) :=
    (ha.continuousOn x hx).tendsto.comp tendsto_snd
  exact (he.prodMk_nhds (hv x hx)).mono_right (nhds_le_uniformity _)

theorem add_zero (hv : UpTo j v w K) (ht : UpTo j t u K) (hK : IsCompact K) :
    UpTo 0 (fun n x => v n x + t n x) (fun x => w x + u x) K :=
  of_moving hK (hv.1.add ht.1)
    ((hv.2.1.and ht.2.1).mono fun _ h => h.1.add h.2)
    (fun _ hx => (hv.moving hx).add (ht.moving hx))

theorem mul_zero (hv : UpTo j v w K) (ht : UpTo j t u K) (hK : IsCompact K) :
    UpTo 0 (fun n x => v n x * t n x) (fun x => w x * u x) K :=
  of_moving hK (hv.1.mul ht.1)
    ((hv.2.1.and ht.2.1).mono fun _ h => h.1.mul h.2)
    (fun _ hx => (hv.moving hx).mul (ht.moving hx))

theorem comp_zero (hv : UpTo j v w H) (ht : UpTo j t u K) (hK : IsCompact K)
    (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) :
    UpTo 0 (fun n x => v n (t n x)) (fun x => w (u x)) K := by
  refine of_moving hK (hv.1.comp ht.1 hu) ?_ ?_
  · filter_upwards [hv.2.1,ht.2.1,hm] with n hn hn' hmn
    exact hn.comp hn' hmn
  intro x hx
  have ht' : Tendsto (fun z : ℕ × ℝ => t z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝[H] (u x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.moving hx,?_⟩
    filter_upwards [tendsto_fst.eventually hm,tendsto_snd.eventually self_mem_nhdsWithin]
      with z hz hz'
    exact hz hz'
  exact (hv.moving (hu hx)).comp (tendsto_fst.prodMk ht')

end UpTo
end SmoothLimit
end TetrationEnergy.Single
