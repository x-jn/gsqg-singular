module

public import GsqgSingular.PropagatorUniformInput

@[expose] public section

/-! # The full-lattice input topology on moving intervals

The input can have arbitrarily large frequencies even at finite cap.
Tracking its constant extension in the common space is equivalent
to testing the summed source norm of differences on the varying
intervals, provided the starting time is continuous.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateIteration (Common pad pad_apply Tracked)
open LateGraph (Moving)
open WeightedStep (extend extend_on)
open scoped Topology

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {ε α L K P Q S f h a D : ℝ} {φ : ℝ → ℝ} {M : ℕ} {G : Grid}

theorem pad_align {A : Moving} (a : ℝ) (x : A.Paths G K (domain ε) M) (j : ℤ) :
    coeff (pad (Icc a 0) x) j = align a (coeff x j) := by
  refine ContinuousMap.ext fun t => ?_
  rw [pad_apply]
  have ht : max A.a t.val ∈ Icc A.a 0 :=
    ⟨le_max_left _ _,max_le A.interval t.property.2⟩
  change coeff x j (projIcc A.a 0 A.interval t) = extend (coeff x j) (max A.a t.val)
  rw [extend_on _ ht]
  exact congrArg (coeff x j) (Subtype.ext (by rw [coe_projIcc,min_eq_right t.property.2]))

theorem pad_coeff_sub {A B : Moving} (a : ℝ) (x : A.Paths G K (domain ε) M)
    (y : B.Paths G K (domain ε) M) :
    coeff (pad (Icc a 0) x - pad (Icc a 0) y) =
    fun j => align a (coeff x j) - align a (coeff y j) := by
  funext j
  rw [coeff_sub,pad_align,pad_align]

variable {T : Type*} [TopologicalSpace T] {A : T → Moving}
    {N : ∀ x, (A x).Paths G K (domain ε) M}
    (H : DiscardScale L P f Q S h a D) (hK : 0 ≤ K)

include hK in
omit [TopologicalSpace T] in
theorem tracked_capped_finite (N : ∀ x, (A x).Paths G K (domain ε) M) (x y : T) :
    Capped.Finite G (ENNReal.ofReal K) H.weights
      (fun j => align a (coeff (N x) j) - align a (coeff (N y) j)) := by
  have hb := common_finite H hK (pad (Icc a 0) (N x) - pad (Icc a 0) (N y))
  rwa [pad_coeff_sub] at hb

theorem tracked_capped_tendsto (hn : Tracked (Icc a 0) N) (x : T) :
    Tendsto (fun y => ‖(tracked_capped_finite H hK N x y).toSpace‖) (𝓝 x) (𝓝 0) := by
  change Continuous (fun y => pad (Icc a 0) (N y)) at hn
  have ht := common_capped_zero H hK (hn.tendsto x)
  refine ht.congr' (.of_forall fun y => ?_)
  change ‖(common_finite H hK (pad (Icc a 0) (N x) - pad (Icc a 0) (N y))).toSpace‖ =
    ‖(tracked_capped_finite H hK N x y).toSpace‖
  rw [Capped.Finite.norm,Capped.Finite.norm,pad_coeff_sub]

variable (w : StripProfile α ε φ) (b c : ℕ)

include H hK in
theorem tracked_common_iff :
    Tracked (Icc a 0) N ↔ ∀ x, Tendsto (fun y =>
      sourceNorm w K L P f Q S h D b c G
        (fun j => align a (coeff (N x) j) - align a (coeff (N y) j))) (𝓝 x) (𝓝 0) := by
  change Continuous (fun y => pad (Icc a 0) (N y)) ↔ _
  rw [continuous_iff_continuousAt]
  apply forall_congr'
  intro x
  have hu := common_tendsto_iff (X := fun y => pad (Icc a 0) (N y))
    (x := pad (Icc a 0) (N x)) (p := 𝓝 x) H w hK b c
  simp only [pad_coeff_sub] at hu
  exact hu

include H hK in
theorem tracked_source (ha : ∀ x, (A x).a ∈ Icc a (-S))
    (hn : Tracked (Icc a 0) N) (x : T) :
    (∀ y, (sourcePrices w K L P f Q S h D b c G
      (fun j => align (A y).a (coeff (N x) j) - coeff (N y) j)).Nonempty) ∧
    Tendsto (fun y => sourceNorm w K L P f Q S h D b c G
      (fun j => align (A y).a (coeff (N x) j) - coeff (N y) j)) (𝓝 x) (𝓝 0) :=
  sourceNorm_of_capped_tendsto (w := w) (F := coeff (N x))
    (F' := fun y => coeff (N y)) H hK ha b c (tracked_capped_finite H hK N x)
    (tracked_capped_tendsto H hK hn x)

include H hK in
theorem tracked_source_iff (ha : ∀ x, (A x).a ∈ Icc a (-S))
    (hs : Continuous (fun x => (A x).a)) :
    Tracked (Icc a 0) N ↔ ∀ x,
      (∀ y, (sourcePrices w K L P f Q S h D b c G
        (fun j => align (A y).a (coeff (N x) j) - coeff (N y) j)).Nonempty) ∧
      Tendsto (fun y => sourceNorm w K L P f Q S h D b c G
        (fun j => align (A y).a (coeff (N x) j) - coeff (N y) j)) (𝓝 x) (𝓝 0) := by
  refine ⟨fun hn => tracked_source H hK w b c ha hn,fun hn => ?_⟩
  apply (tracked_common_iff H hK w b c).mpr
  intro x
  have hx : DiscardScale L P f Q S h (A x).a D :=
    { H with start := ⟨H.start.1.trans (ha x).1,(ha x).2⟩ }
  have he : coeff (pad (Icc (A x).a 0) (N x)) = coeff (N x) := by
    funext j
    rw [pad_align,align_self]
  have hu := (finite_source w hx hK b c
    (common_finite hx hK (pad (Icc (A x).a 0) (N x)))).1
  rw [he] at hu
  exact ((sourceNorm_common_iff (F := coeff (N x)) (F' := fun y => coeff (N y))
    hx H (ha x).1 ha (hs.tendsto x) hK hu).mp (hn x)).2

end GsqgSingular.Propagator
