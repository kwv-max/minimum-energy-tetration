import TetrationEnergy.CylinderPoles

/-! 원통 좌표와 아벨 도함수에서 경계 적분의 정확한 접합 오차를 계산한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Jets

def Abel.weight (A : Abel) (L : ℝ) (x y : ℂ) (p : Edge) (t : ℝ) :=
  p.τ t * (A.D x)⁻¹ * A.D (p.z t) * A.D (expMap L (p.z t)) *
    gap (A.w (p.z t)) (A.w y) (A.w 1)

def Abel.glue (A : Abel) (L : ℝ) (z : ℂ) :=
  A.w (expMap L z) = A.w z ∧ A.D (expMap L z) * df L z = A.D z

variable {A : Abel} {Y L m : ℝ} {x y : ℂ} {p : Edge} {S : Set ℂ}
  {a b : Corner Y L m} {k : ℕ}

theorem paired_density {t : ℝ} (h : A.glue L (p.z t)) (x y : ℂ) (F : ℂ → ℂ) :
    p.density L (fun z => A.density x y z * F z) t =
      A.weight L x y p t * (F (expMap L (p.z t)) - df L (p.z t) * F (p.z t)) := by
  unfold Edge.density Abel.density Abel.weight
  simp only [h.1,← h.2]
  ring

/-- 무한대로 가는 쪽은 역좌표와 반대 부호를 쓴다. -/
def LocalCoord (v a b τ w r s d : ℂ) : Prop :=
  (v = w ∧ a = r ∧ b = s ∧ τ = d) ∨
  (v = w⁻¹ ∧ a = r⁻¹ ∧ b = s⁻¹ ∧ τ = -d ∧
    r ≠ 0 ∧ s ≠ 0 ∧ w-r ≠ 0 ∧ w-s ≠ 0)

lemma coord_eq {v a b τ w r s d : ℂ} (h : LocalCoord v a b τ w r s d) :
    τ * gap v a b = d * gap w r s := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,hr,hs,hr',hs'⟩
  · rfl
  by_cases hw : w = 0
  · simp [hw,gap]
  unfold gap
  linear_combination d * reciprocal_change hw hr hs hr' hs'

structure EndMatch (A : Abel) (x y : ℂ) (a : Corner Y L m) (p : Edge)
    (c : Cylinder) : Prop where
  path : p.z = line a.P a.s
  data : ∀ t ∈ unitI, c.u t = A.D (p.z t) ∧ c.h t = A.D (expMap L (p.z t)) ∧
    LocalCoord (c.v t) c.a c.b (c.factor t) (A.w (p.z t)) (A.w y) (A.w 1)
      (p.τ t * (A.D x)⁻¹)

theorem EndMatch.kernel {c : Cylinder} (h : EndMatch A x y a p c) {t : ℝ} (ht : t ∈ unitI) :
    A.weight L x y p t = c.kernel t := by
  obtain ⟨hu,hh,he⟩ := h.data t ht
  unfold Abel.weight Cylinder.kernel
  rw [hu,hh]
  have hc := coord_eq he
  unfold gap at *
  linear_combination -A.D (p.z t) * A.D (expMap L (p.z t)) * hc

theorem end_pair {c : Cylinder} (h : EndMatch A x y a p c) (hg : ∀ t ∈ unitI, A.glue L (p.z t)) (u : Space k) :
    p.pair L (fun z => A.density x y z * poly k (m:ℂ) (taylor u m) z) = a.integral c u := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  rw [paired_density (hg _ ht),h.kernel ht,h.path]
  rfl

/-- 실수축 가까이에서 휜 중간 경로와 f로 올리는 점들은 하나의 콤팩트 집합에 둔다. -/
structure Cut (A : Abel) (a b : Corner Y L m) (T : Set ℂ) (C H : ℝ) (x : ℂ) where
  y : ℂ
  loop : Loop
  S : Set ℂ
  U : Set ℂ
  geom : Geometry loop L S U y
  poles : Poles A U x y
  glued : ∀ p : Edge, p = loop.top ∨ p = loop.bot ∨ p = loop.mid →
    ∀ t ∈ unitI, A.glue L (p.z t)
  select : y = x ∨ (y = expMap L x ∧ x ∈ T ∧ A.glue L x)
  base : A.D x ≠ 0
  anchor : ‖(A.D x)⁻¹ * A.D 1‖ ≤ C
  lift : ‖(A.D x)⁻¹ * A.D y‖ ≤ C
  middle : ∀ t ∈ unitI, loop.mid.z t ∈ T ∧ ‖A.weight L x y loop.mid t‖ ≤ C
  c : Cylinder
  d : Cylinder
  upper : EndMatch A x y a loop.top c
  lower : EndMatch A x y b loop.bot d
  up : 2*c.C^5 ≤ H*((L:ℂ)*a.P).re*a.s^2
  down : 2*d.C^5 ≤ H*((L:ℂ)*b.P).re*b.s^2

variable {T : Set ℂ} {C H : ℝ}

theorem Cut.kernel_cont (q : Cut A a b T C H x) {e : Corner Y L m} {c : Cylinder}
    (h : EndMatch A x q.y e p c) (ho : p.On L q.S)
    (hp : p = q.loop.top ∨ p = q.loop.bot ∨ p = q.loop.mid) :
    ContinuousOn c.kernel unitI := by
  have hc : ContinuousOn (A.density x q.y) q.S := by
    intro z hz
    exact (q.poles.cont z (q.geom.sub hz) (ne_of_mem_of_not_mem hz q.geom.away)
      (ne_of_mem_of_not_mem hz q.geom.refAway)).mono q.geom.sub
  have hd : Continuous (df L) := by unfold df expMap; fun_prop
  have hf : Continuous (expMap L) := by unfold expMap; fun_prop
  apply ((p.speed.mul (hd.comp_continuousOn p.cont)).mul
    (hc.comp (hf.comp_continuousOn p.cont) (fun t ht => (ho t ht).2))).congr
  intro t ht
  have hg := q.glued p hp t ht
  rw [← h.kernel ht]
  simp only [Abel.weight,Pi.mul_apply,Function.comp_apply,Abel.density,hg.1,← hg.2]
  ring

def Cut.bulk (q : Cut A a b T C H x) (u : Space k) :=
  q.loop.mid.pair L (fun z => A.density x q.y z * poly k (m:ℂ) (taylor u m) z)

theorem Cut.identity (q : Cut A a b T C H x) (u : Space k) :
    ((A.D x)⁻¹ * A.D q.y) * poly k (m:ℂ) (taylor u m) q.y -
      ((A.D x)⁻¹ * A.D 1) * poly k (m:ℂ) (taylor u m) 1 =
      a.integral q.c u + b.integral q.d u + q.bulk u := by
  have he := q.geom.two_points (q.geom.regular
    (q.poles.cleared q.geom.sub q.geom.away q.geom.refAway))
    (show Differentiable ℂ (poly k (m:ℂ) (taylor u m)) by unfold poly; fun_prop)
  unfold Loop.integral at he
  rw [end_pair q.upper (q.glued _ (Or.inl rfl)),
    end_pair q.lower (q.glued _ (Or.inr (Or.inl rfl)))] at he
  exact he.symm

end TetrationEnergy.Seam
