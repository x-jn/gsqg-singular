/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyAffine

@[expose] public section

/-!
# Energy costs for bounded drift and the kernel terms

All constants retain their dependence on the three lengths. In particular
the lower order linear terms lose only P^m and the bounded drift loses
K P^m. The much larger cap on reciprocal weights is used only on terms
at least quadratic in the perturbation and on the prescribed source.
-/

noncomputable section
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word step jet)

structure Cb (m : ℕ) (f : Field) (B : ℝ) : Prop where
  reg : ContDiff ℝ m f
  nonneg : 0 ≤ B
  bound : GlobalEnergy.SupBound 1 m f B

variable {m : ℕ} {f g k ξ : Field} {B C J L : ℝ} {w l r p q : Word}

theorem Cb.val (hf : Cb m f B) : ∀ x, |f x| ≤ B :=
  hf.bound [] (Nat.zero_le _)

theorem Cb.step (hf : Cb (m+1) f B) (i : Bool) : Cb m (step 1 i f) B := by
  refine ⟨step_reg hf.reg i,hf.nonneg,fun w hw => ?_⟩
  rw [← GlobalEnergy.jet_snoc]
  exact hf.bound _ (by simp; omega)

theorem Cb.lower (hf : Cb (m+1) f B) : Cb m f B :=
  ⟨hf.reg.of_le (by simp),hf.nonneg,fun w hw => hf.bound w (Nat.le_succ_of_le hw)⟩

theorem Cb.one (hf : Cb m f B) (hm : 1 ≤ m) (i : Bool) :
    ∀ x, |GlobalEnergy.step 1 i f x| ≤ B := hf.bound [i] hm

theorem Cb.diff (hf : Cb m f B) (hm : 1 ≤ m) : Differentiable ℝ f :=
  hf.reg.differentiable (by exact_mod_cast (show m ≠ 0 by omega))

theorem Cb.product (hf : Cb m f B) (hg : Cb m g L) : Cb m (f*g) (2^m*(B*L)) := by
  have hB := hf.nonneg
  have hL := hg.nonneg
  refine ⟨hf.reg.mul hg.reg,by positivity,?_⟩
  intro w hw x
  refine le_trans (split_bound (q := fun v => v x) (probe_eval x) hf.reg hg.reg hw ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity))
  intro l r h
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hf.bound _ (h.left_le.trans hw) x)
    (hg.bound _ (h.right_le.trans hw) x) (abs_nonneg _) hB

namespace Slice
variable (s : Slice)

theorem P₀ : 0 ≤ s.P := zero_le_one.trans s.scale.large
theorem K₀ : 0 ≤ s.K := zero_le_one.trans s.scale.k_one

theorem A_one : 1 ≤ s.A := by
  have h := s.caps.lower [] (Nat.zero_le _)
  have h₀ := s.caps.upper [] (Nat.zero_le _)
  have hA := s.Apos
  have hh := h.trans (mul_le_mul_of_nonneg_left h₀ hA.le)
  nlinarith

theorem drift_term (hw : w.length ≤ s.m) (hf : Cb s.m f B) (i : Bool)
    (hl : Split w l r) (hn : l ≠ []) :
    |s.test w (jet 1 l f * jet 1 r (step 1 i s.u))| ≤
      B * (s.K * s.P^s.m) * s.E^2 := by
  have h₀ := List.length_pos_iff.mpr hn
  have h₁ := hl.length
  have hr : (i::r).length ≤ s.m := by simp only [List.length_cons]; omega
  have hu := hl.left_le.trans hw
  rw [jet_comm s.regular (w := r) (by simp at hr; omega)]
  have ht := s.triple_bound hw (jet_cont hf.reg hu) (s.testU hr)
    hf.nonneg (hf.bound _ hu)
  refine ht.trans ?_
  have hK := s.K₀
  have hP := s.P₀
  have hR : s.W w * norm₂ (s.Ω * s.U (i::r)) ≤ s.K * s.P^s.m * s.E := by
    refine (mul_le_mul_of_nonneg_right (s.scale.transport hl hw hn i) (norm₂_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.L2 hr) (by positivity)
  exact (mul_le_mul_of_nonneg_left hR (mul_nonneg s.E₀ hf.nonneg)).trans_eq (by ring)

theorem drift (hw : w.length ≤ s.m) (hf : Cb s.m f B) (i : Bool) :
    |s.test w (jet 1 w (f * step 1 i s.u)) -
      s.test w (f * step 1 i (s.U w))| ≤
      2^s.m * (B * (s.K*s.P^s.m)) * s.E^2 := by
  have hB := hf.nonneg
  have hK := s.K₀
  have hP := s.P₀
  rw [U, ← jet_comm s.regular (w := w) (by omega), mul_assoc ((2:ℝ)^s.m)]
  exact (commutator_bound (s.test_add hw) hf.reg (step_reg s.regular i) hw
    (by positivity) (fun _ _ hl hn => s.drift_term hw hf i hl hn)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity))

/-- Both ordered product rules retain every derivative on the kernel input. -/
theorem kernel_split (hw : w.length ≤ s.m) (hg : ContDiff ℝ s.m g)
    (hξ : ContDiff ℝ s.m ξ) (hk : KernelData k s.m s.d s.h C J)
    (h : ∀ l r p q : Word, Split w l r → Split l p q →
      |s.test w ((jet 1 p ξ * act k (s.U q)) * jet 1 r g)| ≤ B)
    (hB : 0 ≤ B) :
    |s.test w (jet 1 w ((ξ * act k s.u)*g))| ≤ 2^s.m * (2^s.m * B) := by
  have ha := hk.regular s.regular s.compact
  refine le_trans (split_bound (s.test_add hw) (mul_reg hξ ha) hg hw ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity))
  intro l r hl
  have h₀ := hl.left_le.trans hw
  refine le_trans (split_bound ((s.test_add hw).mul (jet_cont hg (hl.right_le.trans hw)))
    hξ ha h₀ ?_) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h₀) hB)
  intro p q hq
  rw [hk.commute s.regular s.compact q (hq.right_le.trans h₀)]
  exact h _ _ _ _ hl hq


theorem kernel_commutator (hw : w.length ≤ s.m) (hg : ContDiff ℝ s.m g)
    (hξ : ContDiff ℝ s.m ξ) (hk : KernelData k s.m s.d s.h C J)
    (h : ∀ l r p q : Word, Split w l r → l ≠ [] → Split l p q →
      |s.test w ((jet 1 p ξ * act k (s.U q)) * jet 1 r g)| ≤ B)
    (hB : 0 ≤ B) :
    |s.test w (jet 1 w ((ξ * act k s.u)*g)) -
      s.test w ((ξ * act k s.u) * jet 1 w g)| ≤ 2^s.m * (2^s.m * B) := by
  have ha := hk.regular s.regular s.compact
  refine le_trans (commutator_bound (s.test_add hw) (mul_reg hξ ha) hg hw (by positivity) ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity))
  intro l r hl hn
  have h₀ := hl.left_le.trans hw
  refine le_trans (split_bound ((s.test_add hw).mul (jet_cont hg (hl.right_le.trans hw)))
    hξ ha h₀ ?_) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h₀) hB)
  intro p q hq
  rw [hk.commute s.regular s.compact q (hq.right_le.trans h₀)]
  exact h _ _ _ _ hl hn hq

theorem linear_weight (hw : w.length ≤ s.m) (hl : Split w l r) (hq : Split l p q) :
    s.W w ≤ s.P^s.m * s.W q := by
  have hlen := hl.length
  have hq' := hq.length
  have ha : (r++p).length ≤ s.m := by simp only [List.length_append]; omega
  have he : s.W w = factor s.p s.h (r++p) * s.W q := by
    have h : Split w r l :=
      ⟨(add_comm _ _).trans hl.length, fun i => (add_comm _ _).trans (hl.count i),
       hl.left_nil,hl.right_nil⟩
    unfold W
    rw [split_weight h, split_weight hq, factor_append, mul_assoc]
  rw [he]
  exact mul_le_mul_of_nonneg_right (s.scale.factor_bound ha) (s.Wpos q).le

theorem lower_linear (hw : w.length ≤ s.m) (hl : Split w l r) (hq : Split l p q)
    (hne : q.length < w.length) (hg : Cb s.m g B) (hξ : Cb s.m ξ L)
    (hk : KernelData k s.m s.d s.h C J) :
    |s.test w ((jet 1 p ξ * act k (s.U q)) * jet 1 r g)| ≤
      6 * (C+J) * (L*B) * s.P^s.m * s.E^2 := by
  have hB := hg.nonneg
  have hL := hξ.nonneg
  have hP := s.P₀
  have hE := s.E₀
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  have hm := hne.trans_le hw
  have h₀ := hq.left_le.trans (hl.left_le.trans hw)
  have h₁ := hl.right_le.trans hw
  have ht := s.triple_bound hw (mul_cont (jet_cont hξ.reg h₀) (jet_cont hg.reg h₁))
    (hk.test.act (s.testU hm.le)) (mul_nonneg hL hB) (by
      intro x
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hξ.bound _ h₀ x) (hg.bound _ h₁ x) (abs_nonneg _) hL)
  rw [mul_right_comm]
  refine ht.trans ?_
  have hR : s.W w * norm₂ (s.Ω * act k (s.U q)) ≤ s.P^s.m * (4*(C+J)*s.E) := by
    refine (mul_le_mul_of_nonneg_right (s.linear_weight hw hl hq) (norm₂_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.lower hm hk) (by positivity)
  refine (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ s.E * (L*B))).trans ?_
  rw [show s.E * (L*B) * (s.P^s.m * (4*(C+J)*s.E)) =
    4 * (C+J) * (L*B) * s.P^s.m * s.E^2 by ring]
  gcongr
  norm_num

theorem linear_term (hw : w.length ≤ s.m) (hl : Split w l r) (hq : Split l p q)
    (hg : Cb s.m g B) (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w ((jet 1 p ξ * act k (s.U q)) * jet 1 r g)| ≤
      6 * (C+J) * (L*B) * s.P^s.m * s.E^2 := by
  by_cases hn : q.length < w.length
  · exact s.lower_linear hw hl hq hn hg hξ hk
  have hlen := hl.length
  have hq' := hq.length
  have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have he := (hq.left_nil hp).trans (hl.right_nil hr)
  rw [hr, hp, he, jet, jet, mul_right_comm]
  have hm : 1 ≤ s.m := le_trans (by decide : 1 ≤ 6) s.order
  refine (s.top hw hk (coefficient_mul (hξ.diff hm) (hg.diff hm)
    hξ.val (hξ.one hm) hg.val (hg.one hm))).trans ?_
  have hP : 1 ≤ s.P^s.m := one_le_pow₀ s.scale.large
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  have hB := hg.nonneg
  have hL := hξ.nonneg
  rw [show 3*C*(2*(L*B))*s.E^2 = 6*C*(L*B)*1*s.E^2 by ring]
  gcongr
  exact le_add_of_nonneg_right hJ

theorem linear (hw : w.length ≤ s.m) (hg : Cb s.m g B)
    (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w (jet 1 w ((ξ * act k s.u)*g))| ≤
      2^s.m * (2^s.m * (6*(C+J)*(L*B)*s.P^s.m*s.E^2)) := by
  refine s.kernel_split hw hg.reg hξ.reg hk
    (fun _ _ _ _ hl hq => s.linear_term hw hl hq hg hξ hk) ?_
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  have hB := hg.nonneg
  have hL := hξ.nonneg
  have hP := s.P₀
  positivity


theorem free_ratio (hw : w.length ≤ s.m) (hq : q.length ≤ s.m) :
    s.W w ≤ s.A^2 * s.W q := by
  rw [pow_two, mul_assoc]
  exact (s.caps.upper w hw).trans (le_mul_of_one_le_right s.Apos.le (s.caps.lower q hq))

theorem lower_cost (hw : w.length ≤ s.m) (hq : q.length < s.m)
    (hk : KernelData k s.m s.d s.h C J) :
    s.W w * norm₂ (s.Ω * act k (s.U q)) ≤ s.A^2 * (4*(C+J)*s.E) := by
  refine (mul_le_mul_of_nonneg_right (s.free_ratio hw hq.le) (norm₂_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.lower hq hk) (sq_nonneg _)

theorem quadratic_kernel_low (hw : w.length ≤ s.m) (hp : p.length ≤ s.m)
    (hr : r.length ≤ s.m) (hq : q.length + 3 ≤ s.m)
    (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w ((jet 1 p ξ * act k (s.U q)) * s.U r)| ≤
      12*(C+J)*L*s.A^3*s.E^3 := by
  have hL := hξ.nonneg
  have hA := s.Apos
  have hE := s.E₀
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  have h₀ := s.testU (w := q) (by omega)
  have ht := s.triple_bound hw (mul_cont (jet_cont hξ.reg hp) (hk.test.act h₀).cont)
    (s.testU hr) (show 0 ≤ L*(2*C*(2*(s.A*s.E))) by positivity) (by
      intro x
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hξ.bound _ hp x) (s.local_act hq hk x) (abs_nonneg _) hL)
  have hR := mul_le_mul (s.caps.upper w hw) (s.loose hr) (norm₂_nonneg _) hA.le
  refine ht.trans ((mul_le_mul_of_nonneg_left hR
    (by positivity : 0 ≤ s.E * (L*(2*C*(2*(s.A*s.E)))))).trans ?_)
  rw [show s.E * (L*(2*C*(2*(s.A*s.E)))) * (s.A * (s.A*s.E)) =
    4*C*L*s.A^3*s.E^3 by ring]
  have h4 : 4*C ≤ 12*(C+J) := by linarith
  gcongr

theorem quadratic_input_low (hw : w.length ≤ s.m) (hp : p.length ≤ s.m)
    (hr : r.length + 2 ≤ s.m) (hq : q.length < s.m)
    (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w ((jet 1 p ξ * act k (s.U q)) * s.U r)| ≤
      12*(C+J)*L*s.A^3*s.E^3 := by
  have hL := hξ.nonneg
  have hA := s.Apos
  have hE := s.E₀
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  have ht := s.triple_bound hw
    (mul_cont (jet_cont hξ.reg hp) (s.testU (w := r) (by omega)).cont)
    (hk.test.act (s.testU hq.le)) (show 0 ≤ L*(2*(s.A*s.E)) by positivity) (by
      intro x
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hξ.bound _ hp x) (s.sup hr x) (abs_nonneg _) hL)
  rw [mul_right_comm]
  refine ht.trans ((mul_le_mul_of_nonneg_left (s.lower_cost hw hq hk)
    (by positivity : 0 ≤ s.E*(L*(2*(s.A*s.E))))).trans ?_)
  rw [show s.E*(L*(2*(s.A*s.E)))*(s.A^2*(4*(C+J)*s.E)) =
    8*(C+J)*L*s.A^3*s.E^3 by ring]
  gcongr
  norm_num

theorem quadratic_top (hw : w.length ≤ s.m) (i : Bool)
    (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w ((ξ * act k (s.U w)) * step 1 i s.u)| ≤
      12*(C+J)*L*s.A^3*s.E^3 := by
  have hm := s.order
  have hi : 1 ≤ s.m := by omega
  have hu : Differentiable ℝ (step 1 i s.u) :=
    ((s.regU (w := [i]) hi).differentiable one_ne_zero)
  rw [mul_right_comm]
  have ht := s.top hw hk (coefficient_mul (hξ.diff hi) hu hξ.val (hξ.one hi)
    (s.sup (w := [i]) (by simp; omega)) (fun j => s.sup (w := [j,i]) (by simp; omega)))
  refine ht.trans ?_
  have hL := hξ.nonneg
  have hA := s.Apos
  have hE := s.E₀
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  have ha : s.A ≤ s.A^3 := by
    simpa using pow_le_pow_right₀ s.A_one (by decide : 1 ≤ 3)
  rw [show 3*C*(2*(L*(2*(s.A*s.E))))*s.E^2 = 12*C*L*s.A*s.E^3 by ring]
  have hc : C ≤ C+J := le_add_of_nonneg_right hJ
  gcongr


theorem quadratic_term (hw : w.length ≤ s.m) (hl : Split w l r) (hn : l ≠ [])
    (hq : Split l p q) (i : Bool)
    (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w ((jet 1 p ξ * act k (s.U q)) * jet 1 r (step 1 i s.u))| ≤
      12*(C+J)*L*s.A^3*s.E^3 := by
  have hlen := hl.length
  have hq' := hq.length
  have hne := List.length_pos_iff.mpr hn
  by_cases hh : q.length < w.length
  · have hr : (i::r).length ≤ s.m := by simp; omega
    have hp := hq.left_le.trans (hl.left_le.trans hw)
    rw [jet_comm s.regular (w := r) (by omega)]
    by_cases hc : q.length + 3 ≤ s.m
    · exact s.quadratic_kernel_low hw hp hr hc hξ hk
    have hm := s.order
    exact s.quadratic_input_low hw hp (r := i::r) (by simp; omega) (hh.trans_le hw) hξ hk
  have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have he := (hq.left_nil hp).trans (hl.right_nil hr)
  rw [hr, hp, he, jet, jet]
  exact s.quadratic_top hw i hξ hk

theorem quadratic (hw : w.length ≤ s.m) (i : Bool)
    (hξ : Cb s.m ξ L) (hk : KernelData k s.m s.d s.h C J) :
    |s.test w (jet 1 w ((ξ * act k s.u) * step 1 i s.u)) -
      s.test w ((ξ * act k s.u) * step 1 i (s.U w))| ≤
      2^s.m * (2^s.m * (12*(C+J)*L*s.A^3*s.E^3)) := by
  rw [U, ← jet_comm s.regular (w := w) (by omega)]
  refine s.kernel_commutator hw (step_reg s.regular i) hξ.reg hk
    (fun _ _ _ _ hl hn hq => s.quadratic_term hw hl hn hq i hξ hk) ?_
  have hL := hξ.nonneg
  have hA := s.Apos
  have hE := s.E₀
  have hC := hk.one.nonneg zero_lt_one
  have hJ := hk.small.nonneg s.scale.pos
  positivity

end Slice

end GsqgSingular.EarlyEnergy
