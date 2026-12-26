/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTrackedSpace
public import GsqgSingular.YoungStripLateCompat

@[expose] public section

/-!
# Parity and parameter continuity on varying strip intervals
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open LateIteration (Parity pad pad_coeff clamp Common Tracked)
open LateGraph (Moving)
open PreparedYoung (packetGrid spanBox)
open PacketBudget (cap)
open StripTimes (q)
open scoped ComplexConjugate

namespace Late

variable {Y X : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {J : ℝ≥0∞} {W : Weights Y} {P : Moving}
    {ε α C H T D D' l : ℝ} {m : ℕ} {a : X → Path}

theorem parity_iff (c : ℂ) (u : Space G J W (domain ε) m) :
    Parity c u ↔ Hermitian u ∧ Signed c u := by
  refine and_congr_right fun _ => ?_
  simp only [Signed,atom_value]
  exact ⟨fun h t y j => h j t y,fun h j t y => h t y j⟩

theorem MovingEstimates.parity {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    (h : MovingEstimates P ε α C H l D m a τ L U g) (z : X)
    {u : Graph P.W ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (ho : Parity (-1) u) : Parity 1 (g z u) := by
  obtain ⟨hr,hs⟩ := (parity_iff ..).mp ho
  exact (parity_iff ..).mpr ⟨h.real z hu hr,h.even z hu hs⟩

variable (I : Set ℝ) [CompactSpace I] {Q : X → Moving}
    {σ : X → spanBox l → Icc 0 T} {L U : X → spanBox l → ℝ}
    {g : ∀ z, X → Graph (Q z).W ε C H l m → Graph (Q z).W ε C H l m}
    {f : X → Graph (LateIteration.uniform I) ε C H l m →
      Graph (LateIteration.uniform I) ε C H l m}


variable (hq : ∀ z, (Q z).Q = q l)
    (hg : ∀ z, let ι := embed (Q z) (hq z)
      MovingEstimates (Q z) ε α C H l D m a
        (restrict ι σ) (restrict ι L) (restrict ι U) (g z))
    (hf : Estimates (LateIteration.uniform I) ε α C H l D' m a
      (extend I Q hq σ) (extend I Q hq L) (extend I Q hq U) f)
    (he : 0 < ε) (he' : ε ≤ 1/10)

include hg hf he he'

/-- The common output equals the output of the actual solver, including
at and before the join. Only the reality of u is used for this identity. -/
theorem pad_exact (z : X) (u : Graph (Q z).W ε C H l m)
    (hu : ‖plain (Q z).W ε C H l m u‖ ≤ 1/32) (hr : Hermitian u) :
    let G := packetGrid H l
    let K := cap C l
    pad I (g z z u) =
      dropCap I G K (domain ε) m (f z (liftCap I G K (domain ε) m (pad I u))) := by
  intro G K
  let v := liftCap I G K (domain ε) m (pad I u)
  have hv : ‖v‖ ≤ 1/32 := (lift_bound I u).trans hu
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  refine coeff_eq_of_atoms he he' (fun y i => ?_) j

  let s := clamp I (Q z) t
  have hr' := (hermitian_iff _).mp hr s y
  have h₁ (i : ℤ) : atom v t y i = atom u s y i := lift_atom I u t y i
  have hv' : ∀ j, atom v t y (-j) = conj (atom v t y j) :=
    fun j => by rw [h₁,h₁,hr']
  rw [drop_atom]
  have h₂ : atom (pad I (g z z u)) t y i = atom (g z z u) s y i := by
    rw [atom,atom,pad_coeff]
    rfl
  rw [h₂]
  refine atoms_eq_of_cell ?_ i
  intro x hx
  have hu' := ((hg z).2.2.2.2.2 z u hu s y hr').2 x hx
  have hf' := (hf.2.2.2.2.2 z v hv t y hv').2 x hx
  dsimp only at hu' hf'
  rw [hu',hf',eval_eq_of_atoms h₁]
  rfl


theorem tracked_real (v : ∀ z, Graph (Q z).W ε C H l m)
    (hv : Tracked I (Q:=Q) v)
    (hu : ∀ z, ‖plain (Q z).W ε C H l m (v z)‖ ≤ 1/32)
    (hr : ∀ z, Hermitian (v z)) :
    Tracked I (Q:=Q) (fun z => g z z (v z)) := by
  let B := liftCap I (packetGrid H l) (cap C l) (domain ε) m
  let R := dropCap I (packetGrid H l) (cap C l) (domain ε) m
  have hc : Continuous (fun z => B (pad I (v z))) := B.continuous.comp hv
  have hn : ∀ z, ‖B (pad I (v z))‖ ≤ 1/32 :=
    fun z => (lift_bound I (v z)).trans (hu z)
  have heq : (fun z => pad I (g z z (v z))) =
      fun z => R (f z (B (pad I (v z)))) :=
    funext fun z => pad_exact I hq hg hf he he' z (v z) (hu z) (hr z)
  unfold Tracked
  rw [heq]
  exact R.continuous.comp (hf.2.2.2.1 _ hc hn)


theorem tracked (v : ∀ z, Graph (Q z).W ε C H l m)
    (hv : Tracked I (Q:=Q) v)
    (hu : ∀ z, ‖plain (Q z).W ε C H l m (v z)‖ ≤ 1/32)
    (hr : ∀ z, Parity (-1) (v z)) :
    Tracked I (Q:=Q) (fun z => g z z (v z)) :=
  tracked_real I hq hg hf he he' v hv hu (fun z => (hr z).1)

end Late
end GsqgSingular.YoungStrip

