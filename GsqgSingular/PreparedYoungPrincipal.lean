/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMoment
public import GsqgSingular.PreparedYoungPrice
public import GsqgSingular.CarrierPrincipalClock

@[expose] public section

/-!
# The moving two-mode coefficient as a strong input

The estimate holds pointwise for all moving times with a common
two-atom majorant. It also applies to the primitive and to the
difference from the frozen mode on the last interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set Real
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open Carrier.Principal (InTime ell dual mirror_norm dual_apply freq_one reference reference_apply)
open PacketBudget (gridWeight multiplier)

variable {G : Grid} {P : Moving} {m i : ℕ} {ε K Ω M : ℝ}
    {U : C(P.Time,Jet (domain ε) m)} {u : Jet (domain ε) m}
    {F : P.Time → ℝ}

def pairCost (Ω M : ℝ) (m : ℕ) := 2 * (2^m * exp Ω * M)

theorem single (K : ℝ) (hΩ : P.f ≤ Ω) {j : ℤ} (hj : |G.freq j| = 1)
    (hM : 0 ≤ M) (hu : ∀ t, ‖U t‖ ≤ M * F t) :
    Moment (2^m * exp Ω * M) F (place G (ENNReal.ofReal K) P.W j U) := by
  let c := (2:ℝ)^m * exp Ω * M
  have h : HasSum (fun n : ℤ => if n = j then c else 0) c :=
    hasSum_ite_eq _ _
  refine ⟨_,h.summable,?_,h.tsum_eq.le,?_⟩
  · intro n
    unfold c
    split <;> positivity
  intro n t
  rw [coeff_place]
  by_cases he : n = j
  · rw [ite_eq_left he,ite_eq_left he,he,gridWeight,multiplier,hj,one_add_one_eq_two]

    have hρ : P.W.ρ t ≤ Ω := (P.radius_bounds t).2.trans
      (by unfold Moving.base; linarith only [hΩ,P.fpos])
    have he' : P.W.ρ t * min 1 K ≤ Ω :=
      (mul_le_of_le_one_right (P.W.ρ_nonneg t) (min_le_left _ _)).trans hρ
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') (by positivity))
      (hu t) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold c
    ring
  rw [ite_eq_right he,ite_eq_right he,zero_apply,norm_zero,mul_zero,zero_mul]

theorem both (G : Grid) (K : ℝ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hΩ : P.f ≤ Ω) (hM : 0 ≤ M) (hu : ∀ t, ‖U t‖ ≤ M * F t) :
    Moment (pairCost Ω M m) F (ell G (ENNReal.ofReal K) P.W h₀ hε U) := by
  rw [ell,pairCost,two_mul]
  refine (single (G:=G) (j:=(G.N:ℤ)) (U:=U) K hΩ (by rw [freq_one,abs_one]) hM hu).add
    (single (G:=G) (j:=-(G.N:ℤ)) (U:=dual h₀ hε U) (F:=F) K hΩ
      (by rw [Grid.freq_neg,freq_one,abs_neg,abs_one]) hM ?_)
  intro t
  rw [dual_apply,mirror_norm]
  exact hu t

theorem linear_size (h : InTime P i u U) (hQ : 1 ≤ P.Q) (hu : ‖u‖ ≤ M) (t : P.Time) :
    ‖U t‖ ≤ (1+M) * linear P i t := by
  unfold linear
  split
  · rename_i ht
    exact h.late hQ hu t ⟨ht,t.property.2⟩
  rename_i ht
  exact (h.1 t ⟨t.property.1,(not_le.mp ht).le⟩).trans
    (le_mul_of_one_le_left (mul_nonneg (pow_nonneg P.Qpos.le i) P.re_pos.le)
      (le_add_of_nonneg_right ((norm_nonneg _).trans hu)))


theorem principal (G : Grid) (K : ℝ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : InTime P i u U) (hQ : 1 ≤ P.Q) (hΩ : P.f ≤ Ω) (hu : ‖u‖ ≤ M) :
    let Y := ell G (ENNReal.ofReal K) P.W h₀ hε U
    let V := Carrier.Principal.primitive G (ENNReal.ofReal K) P.W h₀ hε U
    Moment (pairCost Ω (1+M) m) (linear P i) Y ∧
      Moment (pairCost Ω (1+M) m) (linear P i) V := by
  have hm := add_nonneg zero_le_one ((norm_nonneg _).trans hu)
  refine ⟨both G K h₀ hε hΩ hm (linear_size h hQ hu),
    both (U:=(-Complex.I) • U) (F:=linear P i) G K h₀ hε hΩ hm ?_⟩
  intro t
  rw [smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact linear_size h hQ hu t

def errorSize (P : Moving) (i : ℕ) (t : P.Time) :=
  if -P.S ≤ (t:ℝ) then P.Q^(-(1/4):ℝ) * P.r t else P.Q^i * P.re

theorem discrepancy (G : Grid) (K : ℝ) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (h : InTime P i u U) (hQ : 1 ≤ P.Q) (hΩ : P.f ≤ Ω) (hu : ‖u‖ ≤ M) :
    Moment (pairCost Ω (1+M) m) (errorSize P i)
      (ell G (ENNReal.ofReal K) P.W h₀ hε U -
        ell G (ENNReal.ofReal K) P.W h₀ hε (reference P u)) := by
  rw [← Carrier.Principal.ell_sub]
  have hm := (norm_nonneg _).trans hu
  refine both G K h₀ hε hΩ (add_nonneg zero_le_one hm) ?_
  intro t

  rw [sub_apply,errorSize]
  split
  · rename_i ht
    exact (h.2 t ⟨ht,t.property.2⟩).trans
      (le_mul_of_one_le_left (mul_nonneg (Real.rpow_pos_of_pos P.Qpos _).le
        (P.r_pos _).le) (le_add_of_nonneg_right hm))
  rename_i ht
  have hl := (not_le.mp ht).le
  have hh : P.r t ≤ P.Q^i * P.re := (P.r_mono hl).trans
    (le_mul_of_one_le_left P.re_pos.le (one_le_pow₀ hQ))
  refine (norm_sub_le _ _).trans ?_
  rw [reference_apply,norm_smul,Real.norm_of_nonneg (P.r_pos t).le,
    add_mul,one_mul,mul_comm _ ‖u‖]
  exact add_le_add (h.1 t ⟨t.property.1,hl⟩) (mul_le_mul hu hh (P.r_pos _).le hm)

end GsqgSingular.PreparedYoung.Packet
