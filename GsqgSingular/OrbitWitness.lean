/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Orbit
public import GsqgSingular.StripLimitMain

@[expose] public section

/-! # The assertions on one maximal solution at a prescribed time -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace GsqgSingular

/-- All estimates concern the same datum, scalar and velocity.
Time intervals in the uniqueness assertion include every regular endpoint. -/
def WitnessAt (α T : ℝ) : Prop :=
  ∃ (f : Field) (θ : Path) (u : Velocity) (E M : ℝ),
    Datum f ∧ Function.Even f ∧ θ 0 = f ∧
    0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
    Maximal α f θ u ∧ ¬ ExistsThrough α f T ∧ Diverges α θ T ∧
    (¬ ∃ ψ : Path, ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧
      EqOn ψ θ (Ico 0 T)) ∧
    (∀ S ∈ Ioo 0 T, Solves α f S θ u) ∧
    (∀ S ∈ Ico 0 T,
      ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
      ContDiffOn ℝ ∞ u.uncurry (Icc 0 S ×ˢ (univ : Set Point))) ∧
    (∀ S ψ v, Solves α f S ψ v → S < T ∧ EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)) ∧
    BddAbove ((fun t => speedSqMean (u t)) '' Ico 0 T) ∧
    HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier f k‖ ^ 2)) E ∧
    ∀ t ∈ Ico 0 T,
      Function.Even (θ t) ∧ Function.Odd (u t) ∧
      (∀ x, ‖u t x‖ ≤ M) ∧ speedSqMean (u t) ≤ (Nat.cast 2 : ℝ) * M ^ 2 ∧
      FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
      mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
      Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
      Set.range (θ t) = Set.range f ∧
      (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |θ t x| ^ p) cell ∧
        mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
      HasSum (fun k => 1/(Nat.cast 2 : ℝ) * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E

variable {α S T : ℝ}

theorem StripLimit.SymmetricSingularity.witness_at (h : StripLimit.SymmetricSingularity α S)
    (ha : 1 < α) (hu : α < 2) (hp : 0 < T) : WitnessAt α T := by
  obtain ⟨f,hf,he,θ,u,M,hm,hd,hv⟩ := h.prescribed hp
  have hl := hf.2.2.1
  have htime (t : ℝ) : ENNReal.ofReal t < lifetime α f ↔ t < T := by
    rw [hl,ENNReal.ofReal_lt_ofReal_iff hp]
  obtain ⟨_,hno,_,hcost⟩ := finite_cost ha hu hf.1 hl
  obtain ⟨E,hE,hcons⟩ := hm.dynamics ha hu.le hf.1
  have sol (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    hm.solves t ht.1 ((htime t).mpr ht.2)
  have mid := sol (T/2) ⟨half_pos hp,half_lt_self hp⟩
  refine ⟨f,θ,u,E,M,hf.1,he,mid.initial,hp,hl,hm,hno,hd,(hcost _ _ hm).2.1,sol,
    fun t ht => hm.closed_regular ht.1 ((htime t).mpr ht.2),
    fun t ψ v hs => ⟨(htime t).mp (hm.extendible _ ⟨ψ,v,hs⟩),hm.unique t ψ v hs⟩,
    ⟨2 * M ^ 2,?_⟩,hE,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (hv t ⟨ht.1,ht.2.le⟩).2.2
  intro t ht
  obtain ⟨s,hts,hst⟩ := exists_between ht.2
  have hs := sol s ⟨ht.1.trans_lt hts,hst⟩
  have hev : Function.Even (θ t) := fun x =>
    (FlowReflection.symmetry ha hu.le hs he ⟨ht.1,hts.le⟩ x).1
  obtain ⟨ho,hb,hm'⟩ := hv t ⟨ht.1,ht.2.le⟩
  exact ⟨hev,ho,hb,hm',hcons t ht.1 ((htime t).mpr ht.2)⟩

theorem WitnessAt.blowup (h : WitnessAt α T) : ∃ f, BlowupAt α T f := by
  obtain ⟨f,θ,u,_,_,hf,_,_,hp,hl,hm,_,hd,_⟩ := h
  exact ⟨f,hf,hp,hl,θ,u,hm,hd⟩

end GsqgSingular
