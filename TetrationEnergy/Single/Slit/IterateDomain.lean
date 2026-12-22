import TetrationEnergy.Single.Slit.SlitBasic

/-!
# Principal logarithms along a signed orbit

Nonreal inputs stay nonreal under each logarithm. The first logarithm
is also regular on the positive axis and the second on (1,∞).
These are exactly the real cases needed in the half-open lens.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed
open scoped Real ComplexConjugate

variable {L : ℝ} {x : ℂ} {n : ℤ}

def Allowed (n : ℤ) (x : ℂ) : Prop :=
  0 ≤ n ∨ x.im ≠ 0 ∨ (n = -1 ∧ 0 < x.re) ∨ (n = -2 ∧ 1 < x.re)

theorem Allowed.succ (had : Allowed n x) : Allowed (n+1) x := by
  rcases had with hn | hx | ⟨rfl,_⟩ | ⟨rfl,hx⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl hx)
  · exact Or.inl (by norm_num)
  exact Or.inr (Or.inr (Or.inl ⟨by norm_num,zero_lt_one.trans hx⟩))

theorem Allowed.conj (had : Allowed n x) : Allowed n (conj x) := by
  simpa only [Allowed,conj_im,conj_re,neg_ne_zero] using had

theorem Allowed.eventually (had : Allowed n x) : ∀ᶠ y in 𝓝 x, Allowed n y := by
  rcases had with hn | hx | ⟨hn,hx⟩ | ⟨hn,hx⟩
  · exact Eventually.of_forall fun _ => Or.inl hn
  · exact (continuous_im.continuousAt.eventually_ne hx).mono fun _ hy => Or.inr (Or.inl hy)
  · exact ((continuous_re.tendsto x).eventually (lt_mem_nhds hx)).mono fun _ hy =>
      Or.inr (Or.inr (Or.inl ⟨hn,hy⟩))
  exact ((continuous_re.tendsto x).eventually (lt_mem_nhds hx)).mono fun _ hy =>
    Or.inr (Or.inr (Or.inr ⟨hn,hy⟩))

theorem Allowed.slit (had : Allowed n x) (hn : n < 0) : x ∈ slitPlane := by
  rcases had with hm | hx | ⟨_,hx⟩ | ⟨_,hx⟩
  · exact (hn.not_ge hm).elim
  · exact Or.inr hx
  · exact Or.inl hx
  exact Or.inl (zero_lt_one.trans hx)

theorem backward_im_ne_zero (h : Certificate L) (hx : x.im ≠ 0) : (backward L x).im ≠ 0 := by
  rw [backward,div_ofReal_im,log_im]
  exact div_ne_zero (fun he => hx (arg_eq_zero_iff.mp he).2) h.root.Lpos.ne'

theorem backward_re_pos (h : Certificate L) (hx : 1 < x.re) : 0 < (backward L x).re := by
  rw [backward,div_ofReal_re,log_re]
  exact div_pos (Real.log_pos (hx.trans_le (re_le_norm _))) h.root.Lpos

theorem Allowed.back (had : Allowed n x) (h : Certificate L) : Allowed (n+1) (backward L x) := by
  rcases had with hn | hx | ⟨rfl,_⟩ | ⟨rfl,hx⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (backward_im_ne_zero h hx))
  · exact Or.inl (by norm_num)
  exact Or.inr (Or.inr (Or.inl ⟨by norm_num,backward_re_pos h hx⟩))

theorem backward_chain_slit (h : Certificate L) (k : ℕ)
    (had : Allowed (-((k+1:ℕ):ℤ)) x) : (backward L)^[k] x ∈ slitPlane := by
  induction k generalizing x with
  | zero => exact had.slit (by norm_num)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    convert had.back h using 1
    omega

theorem forward_backward (h : Certificate L) (hx : x ≠ 0) :
    forward L (backward L x) = x := by
  rw [forward,backward,mul_div_cancel₀ _ (ofReal_ne_zero.mpr h.root.Lpos.ne'),exp_log hx]

theorem backward_forward (h : Certificate L) (hx : |((L:ℂ)*x).im| < π) :
    backward L (forward L x) = x := by
  rw [backward,forward,log_exp (abs_lt.mp hx).1 (abs_lt.mp hx).2.le,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr h.root.Lpos.ne')]

end TetrationEnergy.Single.Slit
