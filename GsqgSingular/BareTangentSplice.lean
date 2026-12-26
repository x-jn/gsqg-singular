/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentAttached
public import GsqgSingular.EarlyProfileDifference
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/-!
# Spatial jets across the joining times

Only the scalar values have to agree at the joins, as functions on
the plane. They determine all spatial derivatives there. Time rates
may differ on the two closed pieces.
-/

noncomputable section
open Set
namespace GsqgSingular.BareTangent

open Scales FrameChain
open RecoveryEnergy (Divided)
open BareGlue (Confined frameRadius Track)
open EarlyProfile (Spatial)
open GlobalEnergy (shifted)

variable {α b first B c C S : ℝ} {φ : ℝ → ℝ} {m n i N k : ℕ}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    {τ ℓ : ℕ → ℝ} {W Wb : Path}

theorem pieces_continuous {E : Type*} [TopologicalSpace E] {f : ℝ × Point → E}
    (htime : Divided N S τ ℓ)
    (h : ∀ l < N+1, ContinuousOn (fun p : ℝ × Point => f (p.1+τ l,p.2))
      (Icc 0 (ℓ l) ×ˢ (univ : Set Point))) :
    ContinuousOn f (Icc 0 S ×ˢ (univ : Set Point)) := by
  let A (l : Fin (N+1)) := Icc (τ l) (ℓ l+τ l) ×ˢ (univ : Set Point)
  have hc (l : Fin (N+1)) : IsClosed (A l) := isClosed_Icc.prod isClosed_univ
  have hsub : Icc 0 S ×ˢ (univ : Set Point) ⊆ ⋃ l, A l := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    obtain ⟨l,hl,t,ht,he⟩ := htime.cover hs
    change t+τ l = s at he
    rw [← he]
    exact mem_iUnion.mpr ⟨⟨l,hl⟩,⟨le_add_of_nonneg_left ht.1,add_le_add ht.2 le_rfl⟩,hx⟩
  refine ((locallyFinite_of_finite A).continuousOn_iUnion hc ?_).mono hsub
  intro l
  let fwd (p : ℝ × Point) := (p.1 - τ l,p.2)
  have hc' : Continuous fwd := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hm : MapsTo fwd (A l) (Icc 0 (ℓ l) ×ˢ (univ : Set Point)) := by
    intro p hp
    exact ⟨⟨sub_nonneg.mpr hp.1.1,sub_le_iff_le_add.mpr hp.1.2⟩,hp.2⟩
  apply ((h l l.isLt).comp hc'.continuousOn hm).congr
  intro p _
  simp only [Function.comp_apply,fwd,sub_add_cancel]

theorem pieces_spatial (htime : Divided N S τ ℓ)
    (h : ∀ l < N+1, Spatial (ℓ l) k (shifted (τ l) W)) :
    Spatial S k W := by
  constructor
  · intro s hs
    obtain ⟨l,hl,t,ht,rfl⟩ := htime.cover hs
    exact (h l hl).1 t ht
  · intro j hj
    exact pieces_continuous (f := fun p => iteratedFDeriv ℝ j (W p.1) p.2)
      htime fun l hl => (h l hl).2 j hj

theorem recoveredEstimate.attached_clock (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (htime : Divided N S τ ℓ)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hw : ∀ l < N+1, Spatial (ℓ l) k (shifted (τ l) W)) (hb : Spatial S k Wb) :
    Spatial S k (attached y i (barePath ha hu φ m B n z y hi h₀ hS) (W-Wb)) :=
  h.attached_spatial ((pieces_spatial htime hw).sub hb) hconf

theorem recoveredEstimate.attached_track (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (htime : Divided N S τ ℓ)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    {p : ℕ → Path} {pb : Path}
    (hw : ∀ l < N+1, Track (ℓ l) k (shifted (τ l) W) (p l)) (hb : Track S k Wb pb) :
    Spatial S (k+1) (attached y i (barePath ha hu φ m B n z y hi h₀ hS) (W-Wb)) :=
  h.attached_clock htime hconf (fun l hl => (hw l hl).1) hb.1

end GsqgSingular.BareTangent
