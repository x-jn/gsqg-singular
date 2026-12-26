/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticCommon

@[expose] public section

/-!
# Parameter continuity of the genuine nonlinear graph on moving time intervals
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration

variable {I : Set ℝ} [CompactSpace I] {G : Grid} {K ε L r : ℝ}
    {m : ℕ} {Z : Type*} [TopologicalSpace Z]
    {P : Z → Moving} {S : ∀ z, Stretch (P z)} (D : KernelData ε m)

/-- The horizontal scale is observed at the clamped time. -/
def ScaleTracked (I : Set ℝ) (S : ∀ z, Stretch (P z)) : Prop :=
  Continuous fun z => (S z).lam.comp (clamp I (P z))

/-- The inputs are fixed paths. Only two real coordinates vary at
this stage, namely the scale and the time at which the paths are
sampled. This keeps the external parameter space arbitrary. -/
theorem common_symbol_continuous {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hS : ScaleTracked I S) (k : ι → ℝ) (v : ι → C(I,Jet (domain ε) m)) :
    Continuous fun z => D.kernel ((S z).clamped I) k v := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold ScaleTracked at hS
  have hω : Continuous (fun p : Z × I => (S p.1).lam (clamp I (P p.1) p.2)) :=
    (hS.comp continuous_fst).eval continuous_snd
  let A := Set.Ioi (0:ℝ) × I
  let W : Weights A :=
    { LateIteration.uniform A with
      ω := ⟨fun z => z.1.val,continuous_subtypeVal.comp continuous_fst⟩
      ω_pos := fun z => z.1.property }
  let u : ι → C(A,Jet (domain ε) m) := fun i =>
    ⟨fun a => v i a.2,(v i).continuous.comp continuous_snd⟩
  let p : Z × I → A := fun z =>
    (⟨(S z.1).lam (clamp I (P z.1) z.2),(S z.1).pos _⟩,z.2)
  have hp : Continuous p :=
    (hω.subtype_mk (fun z => (S z.1).pos _)).prodMk continuous_snd
  refine ((D.kernel W k u).continuous.comp hp).congr fun z => ?_
  exact kernel_transfer D (W := W) (W' := (S z.1).clamped I) (u := u) (v := v)
    k (p z) z.2 rfl (fun _ => rfl)

theorem Qterm_tracked (hS : ScaleTracked I S) (hL : ∀ z, (S z).maxScale ≤ L)
    (n : ℕ) {u : ∀ z, Fin (n+2) → (P z).Paths G K (domain ε) m}
    (hu : ∀ i, Tracked I (fun z => u z i)) :
    Tracked I (fun z => (S z).Qterm D n (u z)) := by
  unfold Tracked
  simp_rw [common_Qterm]
  refine continuous_family (fun z => (S z).commonFamily I D G (Fin (n+2)))
    (fun z => (S z).commonFamily_cost I D (hL z)) ?_ (continuous_pi hu)
  intro k v
  exact common_symbol_continuous D hS (fun i => G.freq (k i)) v


/-- Only the original physical smallness is used to sum the arities.
The comparison factor L^m occurs once, outside the geometric power. -/
theorem Q_tracked (hS : ScaleTracked I S) (hL : ∀ z, (S z).maxScale ≤ L)
    {u : ∀ z, (P z).Paths G K (domain ε) m} (hu : Tracked I u)
    (hr : 0 ≤ r) (hs : 8*r < 1) (hb : ∀ z, ‖(S z).toPlain (u z)‖ ≤ r) :
    Tracked I (fun z => (S z).Q D (u z)) := by
  let f := fun (n : ℕ) z => pad I ((S z).Qterm D n (fun _ => u z))
  have hc (n : ℕ) : Continuous (f n) :=
    Qterm_tracked D hS hL n (u := fun z _ => u z) (fun _ => hu)
  have hsum := (summable_nat_add_iff 2).mpr
    (Series.summable_majorant m D.cost D.cost_nonneg (mul_nonneg (by norm_num) hr) hs)
  have he (n : ℕ) (z : Z) :
      ‖f n z‖ ≤ L ^ m * (D.cost * (↑(n+2) + 1 : ℝ)^m * (8*r)^(n+2)) :=
    (S z).pad_Qterm_le I D n (hL z) (hb z)
  refine (continuous_tsum hc (hsum.mul_left (L^m)) he).congr fun z => ?_
  have small := (mul_le_mul_of_nonneg_left (hb z) (by norm_num : (0:ℝ) ≤ 8)).trans_lt hs
  exact (pad_sum I ((S z).Q_hasSum D small)).tsum_eq

open Filter
open scoped Topology

/-- No global upper bound is imposed on the parameter family. -/
def LocallyBounded (S : ∀ z, Stretch (P z)) : Prop :=
  ∀ z, ∃ L : ℝ, ∀ᶠ a in 𝓝 z, (S a).maxScale ≤ L

theorem locallyBounded_of_continuous (h : Continuous fun z => (S z).maxScale) :
    LocallyBounded S :=
  fun z => ⟨(S z).maxScale + 1, (h.tendsto z).eventually (ge_mem_nhds (lt_add_one _))⟩

theorem Q_tracked_local (hS : ScaleTracked I S) (hL : LocallyBounded S)
    {u : ∀ z, (P z).Paths G K (domain ε) m} (hu : Tracked I u)
    (hr : 0 ≤ r) (hs : 8*r < 1) (hb : ∀ z, ‖(S z).toPlain (u z)‖ ≤ r) :
    Tracked I (fun z => (S z).Q D (u z)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM⟩ := hL x
  let V := {z | (S z).maxScale ≤ M}
  refine ContinuousOn.continuousAt (s := V) ?_ hM
  rw [continuousOn_iff_continuous_domRestrict]
  exact Q_tracked D (P := fun z : V => P z) (S := fun z => S z) (I := I)
    (u := fun z => u z) (hS.comp continuous_subtypeVal) (fun z => z.property)
    (hu.comp continuous_subtypeVal) hr hs (fun z => hb z)

end GsqgSingular.LateGraph.Moving.Stretch
