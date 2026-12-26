/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationJet
public import GsqgSingular.CarrierStripTracked
public import GsqgSingular.PreparedYoungPacket

@[expose] public section

/-!
# Continuity of all carrier traces at the moving left endpoint

The higher harmonics use their actual coefficient tables, with the
radius evaluated at the starting time. Repeated multiplication by
the cutoff is performed on the full lattice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Carrier Carrier.Lift
open PreparedYoung.Packet (layer series primitive layer_succ)
open LateProfile.Lattice (field_add field_sub field_mask)

variable {I : Type*} [TopologicalSpace I] {ε K Δ B c a : ℝ} {n m p j : ℕ}
  {Q : I → Moving} {G : Grid} {hK : 0 ≤ K}
  {u : ∀ i, (Q i).Paths G K (domain ε) m}

def InitialJets (Q : I → Moving) {G : Grid} {ε K : ℝ} {m : ℕ} (n : ℕ)
    (u : ∀ i, (Q i).Paths G K (domain ε) m) : Prop :=
  JetContinuous ε n (fun i => Capped.field (u i) (Q i).left)

namespace InitialJets

theorem shell (Q : I → Moving) (G : Grid) (K : ℝ) (m n : ℕ)
    {Z : Coeff} (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ)
    (he : 0 < ε) (he' : ε ≤ 1/10) (ha : ∀ i, a ≤ (Q i).a)
    (hr : Continuous fun i => (Q i).r (Q i).a) :
    InitialJets Q n (fun i => Allowance.shellPath (Q i) G K m hZ j) := by
  let g := fun i k => coeff (Allowance.shellPath (Q i) G K n hZ j) k (Q i).left
  refine finite_modulus (Q := Q) (g := g)
    (u := fun i => Allowance.shellPath (Q i) G K m hZ j)
    (Allowance.modeSet_finite G j) he he' ha ?_ ?_ ?_
  · intro i k y
    unfold g
    rw [Allowance.shellPath_entry,Allowance.shellPath_entry]
  · intro k
    simp only [g,Allowance.shellPath_eq]
    exact ((Complex.continuous_ofReal.comp hr).pow j).smul
      (continuous_const (y := shellJet n hZ j (G.freq k)))
  · intro i k hk
    unfold g
    rw [Allowance.shellPath_off (Q i) G K n hZ j k hk]
    rfl

theorem add {v : ∀ i, (Q i).Paths G K (domain ε) m}
    (hu : InitialJets Q n u) (hv : InitialJets Q n v) (he : 0 < ε) :
    InitialJets Q n (fun i => u i + v i) := by
  have h (i : I) : Capped.field (u i + v i) (Q i).left =
      Capped.field (u i) (Q i).left + Capped.field (v i) (Q i).left :=
    funext fun z => field_add (u i) (v i) (Q i).left z.1 z.2
  unfold InitialJets
  simp only [h]
  exact JetContinuous.add hu hv he

theorem times_cutoff (hu : InitialJets Q n u) (he : 0 < ε)
    (hΔ : 1 ≤ Δ) (hr : LateProfile.Primitive.radius Δ 0 < G.period/2)
    (hb : ∀ i, CutBound G Δ 0 m K (Q i).base B c) (hK : 0 ≤ K) :
    InitialJets Q n (fun i => PreparedYoung.Packet.win ((Q i).admissible hK) Δ (u i)) := by
  have h (i : I) :
      Capped.field (PreparedYoung.Packet.win ((Q i).admissible hK) Δ (u i)) (Q i).left =
        (fun z => eta G Δ 0 z.1 * Capped.field (u i) (Q i).left z) :=
    funext fun z => field_mask hK (hb i) (u i) (Q i).left z.1 z.2
  unfold InitialJets
  simp only [h]
  exact JetContinuous.cutoff hu he hΔ hr

theorem layers (hu : InitialJets Q n u) (he : 0 < ε)
    (hΔ : 1 ≤ Δ) (hr : LateProfile.Primitive.radius Δ 0 < G.period/2)
    (hb : ∀ i, CutBound G Δ 0 m K (Q i).base B c) (hK : 0 ≤ K) (j : ℕ) :
    InitialJets Q n (fun i => layer ((Q i).admissible hK) Δ j (u i)) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    simp only [layer_succ]
    exact ih.times_cutoff he hΔ hr hb hK

theorem sum {F : ℕ → ∀ i, (Q i).Paths G K (domain ε) m}
    {s : Finset ℕ} (he : 0 < ε) (hf : ∀ j ∈ s, InitialJets Q n (F j)) :
    InitialJets Q n (fun i => ∑ j ∈ s, F j i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz (i : I) : Capped.field (0 : (Q i).Paths G K (domain ε) m) (Q i).left = 0 := by
      funext z
      have hh := field_sub (0 : (Q i).Paths G K (domain ε) m) 0 (Q i).left z.1 z.2
      rw [sub_self,sub_self] at hh
      exact hh
    simp only [InitialJets,Finset.sum_empty,hz]
    exact JetContinuous.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)) he

theorem carrier {U : ∀ i, ℕ → (Q i).Paths G K (domain ε) m}
    (hu : InitialJets Q n u) (he : 0 < ε)
    (hΔ : 1 ≤ Δ) (hr : LateProfile.Primitive.radius Δ 0 < G.period/2)
    (hb : ∀ i, CutBound G Δ 0 m K (Q i).base B c) (hK : 0 ≤ K)
    (hU : ∀ j ∈ Finset.Icc 2 p, InitialJets Q n (fun i => U i j)) :
    InitialJets Q n (fun i => primitive ((Q i).admissible hK) Δ p (u i) (U i)) := by
  unfold primitive series
  exact (hu.times_cutoff he hΔ hr hb hK).add
    (sum (s := Finset.Icc 2 p) (F := fun j i => layer ((Q i).admissible hK) Δ j (U i j))
      he (fun j hj => (hU j hj).layers he hΔ hr hb hK j)) he

end InitialJets
end GsqgSingular.LateIteration
