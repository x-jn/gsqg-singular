/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRead
public import GsqgSingular.LateIterationDeriv

@[expose] public section

/-!
# The physical equations of the selected primitive

The full linear part and the projection of the forcing enter with
the same sign, including at the zero frequency.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph LateIteration
open GraphLevel (Event bands slice)

variable {P : Moving} {G : Grid}
    {K Δ B c e t : ℝ} {hK : 0 ≤ K} {i N m : ℕ}
    {I : Set ℝ}
    (S : Scheme P G (domain e) m hK Δ) (r : Row P G K (domain e) m)
    (σ : ℝ → ℝ)

theorem step (hs : σ t ∈ Icc P.a 0)
    (hb : CutBound G Δ (i+1) m K P.base B c) (x y : ℝ) :
    sheet σ (S.run r (i+1)).u ((t,x),y) =
      sheet σ (S.run r i).u ((t,x),y) + eta G Δ (i+1) x *
        sheet σ (S.V (S.run r i).f) ((t,x),y) := by
  rw [(S.update r i).1,sheet_eq _ hs,sheet_eq _ hs,sheet_eq _ hs,field_add,
    LateIteration.window,field_mask hK hb]

theorem step_time (i : ℕ) {ν : ℝ → ℝ}
    (ht : t ∈ I) (hs : MapsTo σ I (Icc P.a 0))
    (hσ : HasDerivWithinAt σ (ν t) I t)
    (hd : (S.run r i).Derivatives)
    (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    HasDerivWithinAt (fun s => sheet σ (S.run r i).u ((s,x),y))
      (rate σ ν (S.run r i).d ((t,x),y)) I t :=
  physical_time (Moving.evolves_of_time hd.2) hs ht hσ x hy

theorem rhs_eq (f : P.Paths G K (domain e) m) (s : P.Time) (x y : ℝ) :
    Capped.field (S.rhs f) s (x,y) = S.scale.lam s *
      (Capped.field (S.full.act G K (S.X f)) s (x,y) + Capped.field (Lattice.low K f) s (x,y)) := by
  rw [Scheme.rhs,Moving.Stretch.velocity,
    field_clock _ s x y (w := S.scale.scalar) (a := S.scale.lam s) rfl,field_add]
  rfl

theorem selected_time (i : ℕ) {ν : ℝ → ℝ} {l : ℝ}
    (ht : t ∈ I) (hs : MapsTo σ I (Icc P.a 0))
    (hσ : HasDerivWithinAt σ (ν t) I t)
    (hl : S.scale.lam ⟨σ t,hs ht⟩ = l)
    (hd : ∀ j, P.TimeDeriv (coeff (S.V (S.run r i).f) j)
      (coeff (S.rhs (S.run r i).f) j))
    (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    let f := (S.run r i).f
    let s : P.Time := ⟨σ t,hs ht⟩
    HasDerivWithinAt (fun q => sheet σ (S.V f) ((q,x),y))
      (ν t*l*(Capped.field (S.full.act G K (S.X f)) s (x,y) +
        Capped.field (Lattice.low K f) s (x,y))) I t := by
  intro f s
  have h := physical_time (Moving.evolves_of_time hd) hs ht hσ x hy
  change HasDerivWithinAt _ (ν t * sheet σ (S.rhs f) ((t,x),y)) I t at h
  rw [sheet_eq _ (hs ht),rhs_eq,hl,← mul_assoc] at h
  exact h

theorem period (u : P.Paths G K (domain e) m) (hs : σ t ∈ Icc P.a 0) :
    Primitive.HorizontalPeriod (G.period/2) (sheet σ u) t e :=
  periodic_event (s := t) (F := sheet σ u) (u := u) (t := (⟨σ t,hs⟩ : P.Time)) fun z _ =>
    ((field_eq u _ z.1 z.2).symm.trans (sheet_eq u hs z.1 z.2).symm)

theorem reflect {u : P.Paths G K (domain e) m} (hu : Parity 1 u)
    (hs : σ t ∈ Icc P.a 0) :
    Primitive.Reflected e t (sheet σ u) :=
  reflected (s := t) (F := sheet σ u) (t := (⟨σ t,hs⟩ : P.Time)) hu fun z _ =>
    ((field_eq u _ z.1 z.2).symm.trans (sheet_eq u hs z.1 z.2).symm)

theorem shifted_odd {u : P.Paths G K (domain e) m} (hu : Parity (-1) u)
    (hs : σ t ∈ Icc P.a 0) :
    ∀ x, ∀ y ∈ bands e, sheet σ u ((t,-x),-y) = -sheet σ u ((t,x),y) :=
  odd (F := sheet σ u) (t := (⟨σ t,hs⟩ : P.Time)) (s := t) hu fun z _ =>
    ((field_eq u _ z.1 z.2).symm.trans (sheet_eq u hs z.1 z.2).symm)

theorem graph_odd (hs : σ t ∈ Icc P.a 0)
    (hp : Parity 1 (S.run r N).u) {b : Event → ℝ}
    (hb : ∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y)) :
    ∀ x, ∀ y ∈ bands e,
      Primitive.graph b (sheet σ (S.run r N).u) ((t,-x),-y) =
        -Primitive.graph b (sheet σ (S.run r N).u) ((t,x),y) :=
  Primitive.reflected_graph (reflect σ hp hs) hb

end GsqgSingular.LateProfile.Lattice
