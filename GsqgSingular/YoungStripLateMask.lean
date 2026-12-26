/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTrackedTrial
public import GsqgSingular.LateGraphMask
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# Hermitian and reflection identities for the compact cutoffs
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped LateGraph
open scoped ComplexConjugate

namespace Late

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {K ρ Δ B c : ℝ} {W : Weights Y} {m i : ℕ} {ε : ℝ} {a : ℂ}
    {u v : Space G (ENNReal.ofReal K) W (domain ε) m}

section
variable {φ : ℝ → ℝ}
    (he : ∀ x t, synth G (ENNReal.ofReal K) W (domain ε) m x t v =
      (φ x:ℂ) • synth G (ENNReal.ofReal K) W (domain ε) m x t u)

include he
theorem eval_multiplier (t : Y) (x : ℝ) (y : domain ε) :
    eval G (ENNReal.ofReal K) W m x t y v =
      (φ x:ℂ) * eval G (ENNReal.ofReal K) W m x t y u := by
  simp only [eval,ContinuousLinearMap.comp_apply,he,map_smul,smul_eq_mul]

theorem hermitian_multiplier (hu : Hermitian u) : Hermitian v := by
  refine (hermitian_iff _).mpr fun t y => atom_conj v t y ?_
  intro x
  rw [eval_multiplier he,eval_field hu,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]

theorem field_multiplier (hu : Hermitian u) (t : Y) (x : ℝ) (y : domain ε) :
    field v t (x,y) = φ x * field u t (x,y) := by
  apply Complex.ofReal_injective
  rw [← eval_field (hermitian_multiplier he hu),eval_multiplier he,eval_field hu,
    Complex.ofReal_mul]

theorem signed_multiplier (hφ : Function.Even φ) (hu : Signed a u) : Signed a v := by
  apply signed_of_eval
  intro t y x
  rw [eval_multiplier he,eval_multiplier he,hφ x,hu.eval_eq,mul_left_comm]

theorem signed_multiplier_odd (hφ : Function.Odd φ) (hu : Signed a u) : Signed (-a) v := by
  apply signed_of_eval
  intro t y x
  rw [eval_multiplier he,eval_multiplier he,hφ x,Complex.ofReal_neg,hu.eval_eq,
    neg_mul,neg_mul,mul_left_comm]

end


theorem eta_deriv_odd (G : Grid) (Δ : ℝ) (i : ℕ) : Function.Odd (deriv (eta G Δ i)) := by
  intro x
  have h := deriv_comp_neg (eta G Δ i) x
  rw [show (fun t => eta G Δ i (-t)) = eta G Δ i from funext (eta_even G Δ i)] at h
  exact neg_eq_iff_eq_neg.mp h.symm

variable (h : Admissible W K ρ) (hb : CutBound G Δ i m K ρ B c)
include h hb

theorem hermitian_eta (hu : Hermitian u) :
    Hermitian (h.mask G (domain ε) m (etaCoeff G Δ i) u) :=
  hermitian_multiplier (h.eta_mask hb u) hu

theorem hermitian_derivative (hu : Hermitian u) :
    Hermitian (h.mask G (domain ε) m (dxCoeff G (etaCoeff G Δ i)) u) :=
  hermitian_multiplier (h.derivative_mask hb u) hu

theorem field_eta (hu : Hermitian u) (t : Y) (x : ℝ) (y : domain ε) :
    field (h.mask G (domain ε) m (etaCoeff G Δ i) u) t (x,y) =
      eta G Δ i x * field u t (x,y) :=
  field_multiplier (h.eta_mask hb u) hu t x y

theorem field_derivative (hu : Hermitian u) (t : Y) (x : ℝ) (y : domain ε) :
    field (h.mask G (domain ε) m (dxCoeff G (etaCoeff G Δ i)) u) t (x,y) =
      deriv (eta G Δ i) x * field u t (x,y) :=
  field_multiplier (h.derivative_mask hb u) hu t x y

theorem signed_eta (hu : Signed a u) :
    Signed a (h.mask G (domain ε) m (etaCoeff G Δ i) u) :=
  signed_multiplier (h.eta_mask hb u) (eta_even G Δ i) hu

theorem signed_derivative (hu : Signed a u) :
    Signed (-a) (h.mask G (domain ε) m (dxCoeff G (etaCoeff G Δ i)) u) :=
  signed_multiplier_odd (h.derivative_mask hb u) (eta_deriv_odd G Δ i) hu

omit h hb in
theorem Preserves.real_cut {X : Type*} [TopologicalSpace X] {Q : X → Moving}
    {C H l : ℝ}
    {e : ∀ z, Graph (Q z).W ε C H l m → Graph (Q z).W ε C H l m}
    (hp : Preserves Q ε C H l m e) (z : X)
    (hw : Admissible (Q z).W (PacketBudget.cap C l) ρ)
    (hc : CutBound (PreparedYoung.packetGrid H l) Δ i m (PacketBudget.cap C l) ρ B c)
    (w : Graph (Q z).W ε C H l m) (hs : ‖plain (Q z).W ε C H l m w‖ ≤ 1/32)
    (ho : LateIteration.Parity (-1) w) :
    let G := PreparedYoung.packetGrid H l
    let f := hw.mask G (domain ε) m (etaCoeff G Δ i) (e z w)
    LateIteration.Parity 1 f ∧ ∀ t x (y : domain ε),
      field f t (x,y) = eta G Δ i x * field (e z w) t (x,y) := by
  obtain ⟨hr,he⟩ := (parity_iff ..).mp (hp.1 z w hs ho)
  exact ⟨(parity_iff ..).mpr ⟨hermitian_eta hw hc hr,signed_eta hw hc he⟩,
    field_eta hw hc hr⟩

end Late
end GsqgSingular.YoungStrip

