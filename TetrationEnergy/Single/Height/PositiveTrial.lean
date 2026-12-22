import TetrationEnergy.Single.Problem
import TetrationEnergy.Single.Height.FlowSeed
import TetrationEnergy.Single.Height.FiniteFlow
import TetrationEnergy.Single.Height.FiniteSeam
import TetrationEnergy.Single.Height.RecoverCongr

/-! A positive admissible continuous Sobolev representative gives a
genuine two-sided inverse and a Cᵏ real tetration at that same order k.
The arbitrary extension of g outside the unit interval plays no role. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding
variable {n k : ℕ} {a b L : ℝ} {g v t : ℝ → ℝ}

/-- The regular extension of the inverse on the basic height interval. -/
structure FiniteFlow (n : ℕ) (v t : ℝ → ℝ) : Prop where
  same : EqOn t (recoveredInverse v) (Icc (-1) 0)
  regular : ∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (n+1 : ℕ) t x
  ode : ∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv t y = time v 1 * v (t y)

def finiteSeed (n : ℕ) (v : ℝ → ℝ) := Classical.epsilon (FiniteFlow n v)

theorem finiteSeed_spec (hv : Speed a b v) (ha : ContDiff ℝ n v) :
    FiniteFlow n v (finiteSeed n v) := by
  obtain ⟨u,h₀,h₁,h₂⟩ := Recover.finite_flow hv ha
  exact Classical.epsilon_spec (show ∃ t, FiniteFlow n v t from ⟨u,h₀,h₁,h₂⟩)

namespace FiniteFlow
variable (p : FiniteFlow n v t) (hv : Speed a b v)
include p hv

theorem seed : HeightSeed t := (HeightSeed.of_speed hv).congr p.same.symm

theorem smooth (hL : 0 < L) (ha : ContDiff ℝ n v) (hf : AdmissibleFunction n L g)
    (he : EqOn g v (Icc 0 1)) :
    ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ (n+1 : ℕ) (heightExtension L t) x := by
  have hs := p.seed hv
  have hj := finite_flow_jets hs.neg_one hs.zero p.regular
    (fun _ _ => ha.contDiffAt) p.ode (hf.julia_of_extension ha he)
  apply (hs.solution hL).contDiffAt_of_Ioc hL
  intro x hx
  rcases hx.2.eq_or_lt with hz | hz
  · subst x
    have h₀ : ContDiffAt ℝ (n+1 : ℕ) (fun x => t (x-1)) 0 :=
      (p.regular _ (by norm_num : (0:ℝ)-1 ∈ Icc (-1) 0)).comp 0
        (f := fun x : ℝ => x-1) (contDiffAt_id.sub contDiffAt_const)
    exact contDiffAt_join_of_contDiffAt (p.regular _ (by simp))
      ((contDiffAt_const.mul h₀).exp) (hs.sides L).1 (hs.sides L).2 hj
  · apply (p.regular x ⟨hx.1.le,hz.le⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem (show x ∈ Ioo (-1:ℝ) 0 from ⟨hx.1,hz⟩)] with y hy
    exact heightExtension_base _ (Ioo_subset_Icc_self hy)

end FiniteFlow

/-- A real height on the full domain, obtained from travel time. -/
def recoveredTower (L : ℝ) (g : ℝ → ℝ) := heightExtension L (recoveredInverse g)

structure Recovers (L : ℝ) (k : ℕ) (g : ℝ → ℝ) : Prop where
  positive : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x
  onto : BijOn (recoveredAbel g) (Icc 0 1) (Icc (-1) 0)
  bijective : BijOn (recoveredTower L g) (Icc (-1) 0) (Icc 0 1)
  inverse : InvOn (recoveredTower L g) (recoveredAbel g) (Icc 0 1) (Icc (-1) 0)
  solution : HeightSolution L (recoveredTower L g)
  smooth : ContDiffOn ℝ k (recoveredTower L g) (Ioi (-2))
  speedSmooth : ContDiffOn ℝ (k-1 : ℕ) g (Icc 0 1)
  abelSmooth : ContDiffOn ℝ k (recoveredAbel g) (Icc 0 1)
  inverseSmooth : ContDiffOn ℝ k (recoveredInverse g) (Icc (-1) 0)
  travel : 0 < time g 1
  differential : ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (recoveredAbel g) ((g x)⁻¹ / time g 1) (Icc 0 1) x

theorem Trial.recovers (h : Trial L k g) (hL : 0 < L) (hk : 0 < k)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x) : Recovers L k g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨a,b,hg⟩ := Recover.speed_of_continuous h.2.1 hp
  have hb : EqOn (recoveredTower L g) (recoveredInverse g) (Icc (-1) 0) :=
    fun _ hx => heightExtension_base L hx
  obtain ⟨v,ha,he⟩ := contDiff_extension_Icc zero_lt_one (h.1.contDiffOn h.2.1)
  have hv : Speed a b v := ⟨hg.pos,ha.continuous.continuousOn,
    fun x hx => (hg.lower x hx).trans_eq (he hx),fun x hx => (he hx).symm.trans_le (hg.upper x hx)⟩
  have ht := finiteSeed_spec hv ha
  have hs := ht.smooth hv hL ha ((trial_iff hL hk).mp h) he
  have hi := heightExtension_congr hL (ht.seed hv)
    (ht.same.trans (Rate.recoveredInverse_congr he.symm))
  refine ⟨hp,Recover.abel_bijective hg,(Recover.inverse_bijective hg).congr hb.symm,
    ⟨fun _ hx => (hb ((Recover.abel_bijective hg).mapsTo hx)).trans ((Recover.inverse hg).1 hx),
      fun _ hx => (congrArg (recoveredAbel g) (hb hx)).trans ((Recover.inverse hg).2 hx)⟩,
    (HeightSeed.of_speed hg).solution hL,?_,h.1.contDiffOn h.2.1,?_,?_,
    Recover.time_pos hg,fun _ hx => Recover.abel_derivative hg hx⟩
  · exact (show ContDiffOn ℝ (n+1 : ℕ) (heightExtension L (finiteSeed n v)) (Ioi (-2)) from
      fun x hx => (hs x hx).contDiffWithinAt).congr hi.symm
  · obtain ⟨_,_,hs,_,hA⟩ := Recover.finite_abel_interval hv ha
    exact (show ContDiffOn ℝ (n+1 : ℕ) (recoveredAbel v) (Icc 0 1) from
      fun x hx => (hA x (hs hx)).1.contDiffWithinAt).congr (Rate.recoveredAbel_congr he)
  · exact (show ContDiffOn ℝ (n+1 : ℕ) (finiteSeed n v) (Icc (-1) 0) from
      fun x hx => (ht.regular x hx).contDiffWithinAt).congr
        (ht.same.trans (Rate.recoveredInverse_congr he.symm)).symm

/-- Travel time is precisely the proportionality factor between the
derivative of the real tower and the speed at the corresponding point.
The equality also holds at both integer endpoint heights. -/
theorem Recovers.derivative (h : Recovers L k g) (hk : 0 < k)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    deriv (recoveredTower L g) (recoveredAbel g x) = time g 1 * g x := by
  have hm : -2 < recoveredAbel g x := lt_of_lt_of_le (by norm_num) (h.onto.mapsTo hx).1
  have hd := (h.smooth.contDiffAt (Ioi_mem_nhds hm)).differentiableAt
    (by exact_mod_cast hk.ne')
  have he : HasDerivWithinAt (fun t : ℝ => t)
      (deriv (recoveredTower L g) (recoveredAbel g x) * ((g x)⁻¹ / time g 1)) (Icc 0 1) x :=
    (hd.hasDerivAt.comp_hasDerivWithinAt x (h.differential x hx)).congr_of_mem
      (fun _ hy => (h.inverse.1 hy).symm) hx
  have hu := uniqueDiffOn_Icc zero_lt_one x hx
  have eq := (he.derivWithin hu).symm.trans ((hasDerivAt_id' x).hasDerivWithinAt.derivWithin hu)
  have hgt := (h.positive _ hx).ne'
  have ht := h.travel.ne'
  field_simp at eq
  linarith

theorem Recovers.speed_ratio (h : Recovers L k g) (hk : 0 < k) (h₀ : g 0 = 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    g x = deriv (recoveredTower L g) (recoveredAbel g x) /
      deriv (recoveredTower L g) (-1) := by
  have hzero : recoveredAbel g 0 = -1 := by simp [recoveredAbel,time]
  have hd := h.derivative hk (left_mem_Icc.mpr zero_le_one)
  rw [hzero,h₀,mul_one] at hd
  rw [h.derivative hk hx,hd,mul_div_cancel_left₀ _ h.travel.ne']

end TetrationEnergy.Single
