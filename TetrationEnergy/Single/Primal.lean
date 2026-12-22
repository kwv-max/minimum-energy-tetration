import TetrationEnergy.Single.Taylor

/-! Integral representation with free jets up to k-1 and free density
p = g^(k)/k!. No mean-zero constraint and no matrix in the definition. -/
noncomputable section
namespace TetrationEnergy.Single
open Jets Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {L : ℝ}

structure Primal (n : ℕ) where
  jet : Fin n → ℝ
  p : H

def Primal.left (u : Primal n) (z : ℝ) :=
  1 + ∑ j : Fin n, u.jet j * z^(j.val+1)

def Primal.remainder (u : Primal n) (z x : ℝ) :=
  ((n:ℝ)+1) * ∫ t in (0:ℝ)..x, (z-t)^n*u.p t

def Primal.value (u : Primal n) (x : ℝ) := u.left x + u.remainder x x
def Primal.right (u : Primal n) (z : ℝ) := u.left z + u.remainder z 1

def Primal.error (u : Primal n) (L z : ℝ) :=
  u.right (Real.exp (L*z)) - L * Real.exp (L*z) * u.left z

def Primal.matches (u : Primal n) (L : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ n → iteratedDeriv i (u.error L) 0 = 0

def Primal.energy (u : Primal n) := ((n+1).factorial : ℝ)^2 * ‖u.p‖^2

def Data.raw (d : Data n) : Primal n := ⟨fun j => d.coeff j.castSucc,d.density⟩
def Primal.pack (u : Primal n) : Data n :=
  ⟨Fin.lastCases ⟪mon 0,u.p⟫ u.jet,center u.p⟩

theorem raw_pack (u : Primal n) : u.pack.raw = u := by
  have h : u.pack.density = u.p := by
    simp [Data.density,Primal.pack,center]
  unfold Data.raw
  rw [h]
  simp [Primal.pack]

theorem pack_raw (d : Data n) (h : ⟪mon 0,d.tail⟫ = 0) : d.raw.pack = d := by
  have he : ⟪mon 0,d.density⟫ = d.coeff (Fin.last n) := by
    rw [Data.density,inner_add_right,real_inner_smul_right,mass_one,h,mul_one,add_zero]
  have hj : Fin.lastCases (d.coeff (Fin.last n)) (fun i : Fin n => d.coeff i.castSucc) =
      d.coeff := by
    funext j
    induction j using Fin.lastCases <;> simp
  simp only [Data.raw,Primal.pack,center,he,hj]
  simp [Data.density]

theorem raw_left (d : Data n) (z : ℝ) :
    d.raw.left z = d.left z - d.coeff (Fin.last n)*z^(n+1) := by
  rw [Primal.left,Data.left,Fin.sum_univ_castSucc]
  simp [Data.raw,← add_assoc]

theorem power_integral (n : ℕ) (x z : ℝ) :
    ((n:ℝ)+1) * (∫ t in (0:ℝ)..x, (z-t)^n) = z^(n+1)-(z-x)^(n+1) := by
  have he (t : ℝ) (_ : t ∈ uIcc 0 x) :
      HasDerivAt (fun y => -((z-y)^(n+1))) (((n:ℝ)+1)*(z-t)^n) t := by
    simpa using! ((((hasDerivAt_id' t).const_sub z).pow (n+1)).neg)
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((show Continuous (fun t => ((n:ℝ)+1)*(z-t)^n) by fun_prop).intervalIntegrable _ _)]
  simp
  ring

theorem raw_remainder (d : Data n) (z : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    d.raw.remainder z x =
      d.rem z x + d.coeff (Fin.last n)*(z^(n+1)-(z-x)^(n+1)) := by
  let a := d.coeff (Fin.last n)
  have h : (∫ t in (0:ℝ)..x, (z-t)^n*d.raw.p t) =
      ∫ t in (0:ℝ)..x, (z-t)^n*d.tail t + a*(z-t)^n := by
    rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    have hv : (⇑d.raw.p) =ᵐ[μ] (fun t => a+d.tail t) := by
      filter_upwards [Lp.coeFn_add (a • mon 0) d.tail,Lp.coeFn_smul a (mon 0),mon_ae 0]
        with t ht hs hm
      change (a • mon 0 + d.tail : H) t = _
      rw [ht,Pi.add_apply,hs,Pi.smul_apply,hm]
      simp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) hv] with t ht
    rw [ht]
    ring
  have hv : IntervalIntegrable (fun t => (z-t)^n*d.tail t) volume 0 x := by
    apply IntervalIntegrable.continuousOn_mul _ (by fun_prop)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
      ((show IntegrableOn d.tail (Icc (0:ℝ) 1) volume from (Lp.memLp d.tail).integrable
        (by norm_num)).mono_set (Icc_subset_Icc_right hx.2))
  rw [Primal.remainder,h,intervalIntegral.integral_add hv
    ((show Continuous (fun t => a*(z-t)^n) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul a, Data.rem, ← power_integral]
  unfold a
  ring

theorem raw_value (d : Data n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    d.raw.value x = d.value x := by
  rw [Primal.value,raw_left,raw_remainder d x hx,Data.value]
  simp

theorem raw_right (d : Data n) (z : ℝ) :
    d.raw.right z = d.right z - d.coeff (Fin.last n)*(z-1)^(n+1) := by
  rw [Primal.right,raw_left,raw_remainder d z (right_mem_Icc.mpr zero_le_one),Data.right]
  ring


def Data.realDefect (d : Data n) (L z : ℝ) :=
  d.right (Real.exp (L*z)) - L*Real.exp (L*z)*d.left z

theorem seam_analytic (d : Data n) (L : ℝ) : AnalyticAt ℝ (d.seam L) 0 := by
  unfold Data.seam Data.right
  simp_rw [moment_sum]
  unfold Data.left
  fun_prop

theorem real_order (d : Data n) (hL : 0 < L) :
    analyticOrderAt (d.realDefect L) 0 = analyticOrderAt (d.seam L) 0 := by
  let e := fun z => Real.exp (L*z)
  let g := fun z => L*z
  have he : d.realDefect L = e * (d.seam L ∘ g) := by
    funext z
    simp only [Pi.mul_apply,Function.comp_apply,e,g,Data.realDefect,Data.seam,
      mul_div_cancel_left₀ _ hL.ne',Real.exp_neg]
    field_simp
  have hg : AnalyticAt ℝ g 0 := by unfold g; fun_prop
  have hd : deriv g 0 ≠ 0 := by simpa [g] using hL.ne'
  have ha : AnalyticAt ℝ e 0 := by unfold e; fun_prop
  have hs : AnalyticAt ℝ (d.seam L ∘ g) 0 :=
    (show AnalyticAt ℝ (d.seam L) (g 0) by simpa [g] using seam_analytic d L).comp hg
  rw [he,analyticOrderAt_mul ha hs, ha.analyticOrderAt_eq_zero.mpr (Real.exp_ne_zero _),zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hg hd]
  simp [g]

private theorem correction_order (k : ℕ) {a b : ℝ → ℝ}
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (hz : b 0 = 0)
    (hd : deriv b 0 ≠ 0) :
    (k:ℕ∞) ≤ analyticOrderAt (a * b^k) 0 := by
  have h := hb.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  simp only [hz,sub_zero] at h
  rw [analyticOrderAt_mul ha (hb.pow k),analyticOrderAt_pow hb,h,nsmul_eq_mul,mul_one]
  exact le_add_self

theorem raw_matches (d : Data n) (hL : 0 < L) :
    d.raw.matches L ↔ ∀ i : ℕ, i ≤ n → iteratedDeriv i (d.seam L) 0 = 0 := by
  let a := d.coeff (Fin.last n)
  let f := fun x => Real.exp (L*x)
  let u := (fun _ : ℝ => a) * (fun x => f x - 1)^(n+1)
  let v := (fun x => L*f x*a) * (id : ℝ → ℝ)^(n+1)
  have hd : deriv (fun x => f x - 1) 0 ≠ 0 := by
    have hh := (((hasDerivAt_id' (0:ℝ)).const_mul L).exp.sub_const 1).deriv
    unfold f
    rw [hh]
    simpa using hL.ne'
  have hu : ↑(n+1:ℕ) ≤ analyticOrderAt u 0 := correction_order (n+1) analyticAt_const
    (by unfold f; fun_prop) (by simp [f]) hd
  have hv : ↑(n+1:ℕ) ≤ analyticOrderAt v 0 := correction_order (n+1)
    (by unfold f; fun_prop) analyticAt_id rfl (by simp)
  have hc : ↑(n+1:ℕ) ≤ analyticOrderAt (v-u) 0 := (le_min hv hu).trans le_analyticOrderAt_sub
  have he : d.raw.error L = d.realDefect L + (v-u) := by
    funext z
    simp only [Primal.error,raw_right,raw_left,Data.realDefect,Pi.add_apply,Pi.mul_apply,
      Pi.sub_apply,Pi.pow_apply,id_eq,u,v,f,a]
    ring
  have hr : AnalyticAt ℝ (d.raw.error L) 0 := by
    rw [he]
    unfold Data.realDefect Data.right
    simp_rw [moment_sum]
    unfold Data.left u v f
    fun_prop
  have hiff : (↑(n+1:ℕ) ≤ analyticOrderAt (d.raw.error L) 0) ↔
      ↑(n+1:ℕ) ≤ analyticOrderAt (d.realDefect L) 0 := by
    constructor
    · intro h
      have hh := (le_min h hc).trans le_analyticOrderAt_sub
      rwa [he, add_sub_cancel_right] at hh
    · intro h
      rw [he]
      exact (le_min h hc).trans le_analyticOrderAt_add
  rw [real_order d hL,natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hr,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (seam_analytic d L)] at hiff
  simpa only [Primal.matches,Nat.lt_succ_iff] using hiff

theorem pack_fits (u : Primal n) (hL : 0 < L) :
    u.pack.Fits L ↔ u.matches L := by
  rw [← glued_iff hL,Data.Glued, ← raw_matches _ hL,raw_pack]
  exact and_iff_right (centered u.p)

theorem raw_energy (d : Data n) :
    d.raw.energy = ((n+1).factorial : ℝ)^2 * d.energy := rfl

def minimizer (n : ℕ) (L : ℝ) := (best n L).raw

def Primal.IsMinimum (u : Primal n) (L : ℝ) : Prop :=
  u.matches L ∧ ∀ v : Primal n, v.matches L → u.energy ≤ v.energy

theorem is_minimizer (n : ℕ) (hL : 0 < L) :
    (minimizer n L).IsMinimum L := by
  refine ⟨(raw_matches _ hL).mpr (((glued_iff hL _).mpr (best_fits n hL)).2),?_⟩
  intro v hv
  have h := minimum_le hL ((pack_fits v hL).mpr hv)
  rw [minimizer,raw_energy, ← raw_pack v,raw_energy]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem primal_unique (n : ℕ) (hL : 0 < L) :
    ∃! u : Primal n, u.IsMinimum L := by
  refine ⟨minimizer n L, is_minimizer n hL,?_⟩
  intro u hu
  have hv : u.pack.Fits L := (pack_fits u hL).mpr hu.1
  have hb : ∀ d : Data n, d.Fits L → u.pack.energy ≤ d.energy := by
    intro d hd
    have ht := hu.2 d.raw ((raw_matches _ hL).mpr (((glued_iff hL _).mpr hd).2))
    rw [← raw_pack u,raw_energy,raw_energy] at ht
    exact le_of_mul_le_mul_left ht (by positivity)
  have he := (unique_minimum n hL).unique ⟨hv,hb⟩
    ⟨best_fits n hL,fun _ hd => minimum_le hL hd⟩
  exact (raw_pack u).symm.trans (congrArg Data.raw he)

theorem minimizer_degree (n : ℕ) (L : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2*n+1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, (minimizer n L).value x = p.eval x := by
  obtain ⟨p,hp,he⟩ := best_degree n L
  exact ⟨p,hp,fun x hx => (raw_value _ hx).trans (he x hx)⟩

end TetrationEnergy.Single
