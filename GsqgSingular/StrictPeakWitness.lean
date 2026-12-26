/- Adapted from Jianuo Xu, OrbitWitness.lean. CC BY 4.0.
   The given rescaled datum, scalar and velocity are retained as parameters. -/
module

public import GsqgSingular.StrictPeakTorus
public import GsqgSingular.OrbitWitness

@[expose] public section

/-! # Regularity and conservation for the very same strict-peak solution -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace GsqgSingular.StrictPeak

variable {α S T : ℝ} {f : Field} {θ : Path} {u : Velocity} {E M : ℝ}

/-- Keep the trajectory explicit. Its equality set is precisely the period lattice. -/
structure Witness (α T : ℝ) (f : Field) (θ : Path) (u : Velocity) (E M : ℝ) : Prop
    extends Prescribed α T f θ u M where
  initial : θ 0 = f
  no_extension : ¬ ExistsThrough α f T
  no_smooth_extension : ¬ ∃ ψ : Path, ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧
    EqOn ψ θ (Ico 0 T)
  solves : ∀ S ∈ Ioo 0 T, Solves α f S θ u
  smooth : ∀ S ∈ Ico 0 T,
    ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
    ContDiffOn ℝ ∞ u.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  unique : ∀ S ψ v, Solves α f S ψ v → S < T ∧ EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)
  bounded : BddAbove ((fun t => speedSqMean (u t)) '' Ico 0 T)
  hamiltonian : HasSum (fun k => 1/2 * (symbol α k * ‖fourier f k‖ ^ 2)) E
  dynamics : ∀ t ∈ Ico 0 T,
    Function.Even (θ t) ∧ Function.Odd (u t) ∧
    (∀ x, ‖u t x‖ ≤ M) ∧ speedSqMean (u t) ≤ 2 * M ^ 2 ∧
    FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
    mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
    Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
    Set.range (θ t) = Set.range f ∧
    (∀ p : ℝ, 0 ≤ p → IntegrableOn (fun x => |θ t x| ^ p) cell ∧
      mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p)) ∧
    HasSum (fun k => 1/2 * (symbol α k * ‖fourier (θ t) k‖ ^ 2)) E

theorem Prescribed.witness (h : Prescribed α T f θ u M) (ha : 1 < α) (hu : α < 2) :
    ∃ E, Witness α T f θ u E M := by
  have hf := h.blowup
  have hp := hf.2.1
  have hl := hf.2.2.1
  have hm := h.maximal
  have htime (t : ℝ) : ENNReal.ofReal t < lifetime α f ↔ t < T := by
    rw [hl,ENNReal.ofReal_lt_ofReal_iff hp]
  obtain ⟨_,hno,_,hcost⟩ := finite_cost ha hu hf.1 hl
  obtain ⟨E,hE,hcons⟩ := hm.dynamics ha hu.le hf.1
  have sol (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    hm.solves t ht.1 ((htime t).mpr ht.2)
  have mid := sol (T/2) ⟨half_pos hp,half_lt_self hp⟩
  refine ⟨E,h,mid.initial,hno,(hcost _ _ hm).2.1,sol,
    fun t ht => hm.closed_regular ht.1 ((htime t).mpr ht.2),
    fun t ψ v hs => ⟨(htime t).mp (hm.extendible _ ⟨ψ,v,hs⟩),hm.unique t ψ v hs⟩,
    ⟨2 * M ^ 2,?_⟩,hE,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (h.velocity t ⟨ht.1,ht.2.le⟩).2.2
  intro t ht
  obtain ⟨s,hts,hst⟩ := exists_between ht.2
  have hs := sol s ⟨ht.1.trans_lt hts,hst⟩
  have hev : Function.Even (θ t) := fun x =>
    (FlowReflection.symmetry ha hu.le hs h.even ⟨ht.1,hts.le⟩ x).1
  obtain ⟨ho,hb,hm'⟩ := h.velocity t ⟨ht.1,ht.2.le⟩
  exact ⟨hev,ho,hb,hm',hcons t ht.1 ((htime t).mpr ht.2)⟩

theorem Witness.forget (h : Witness α T f θ u E M) : WitnessAt α T :=
  ⟨f,θ,u,E,M,h.blowup.1,h.even,h.initial,h.blowup.2.1,h.blowup.2.2.1,
    h.maximal,h.no_extension,h.diverges,h.no_smooth_extension,h.solves,h.smooth,
    h.unique,h.bounded,h.hamiltonian,h.dynamics⟩

theorem Witness.scalar_bound (h : Witness α T f θ u E M) :
    BddAbove ((fun t => mean (fun x => θ t x ^ 2)) '' Ico 0 T) := by
  refine ⟨mean (fun x => f x ^ 2),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (h.dynamics t ht).2.2.2.2.2.2.1.le

theorem Witness.peak_iff (h : Witness α T f θ u E M) (t : ℝ) (ht : t ∈ Ico 0 T) (x : Point) :
    θ t x = θ t 0 ↔ x ∈ range lattice := h.toPrescribed.eq_iff t ht x

theorem Singularity.witness_at (h : Singularity α S) (ha : 1 < α) (hu : α < 2)
    (hp : 0 < T) : ∃ f θ u E M, Witness α T f θ u E M := by
  obtain ⟨f,θ,u,M,hp'⟩ := h.prescribed hp
  obtain ⟨E,hE⟩ := hp'.witness ha hu
  exact ⟨f,θ,u,E,M,hE⟩

end GsqgSingular.StrictPeak
