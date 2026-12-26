/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCompact
public import GsqgSingular.CausalObserved

@[expose] public section

/-!
# Compactness for all transported subsums

The two inputs to the physical passive transport map vary independently.
Only the active datum needs to survive. One compact set then contains
the marked scalars for every threshold and every reading of the clock.
This argument does not differentiate the reparametrization of time.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability TorusFlow Scales FiniteHistory
open TrialUpdate (Domain)
open Causal.Observed (matrix matrix_speed)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C T : ℝ} {K : ℕ → ℝ}

theorem compact_passives (ha : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    {X Y : Set Smooth} (hx : IsCompact X) (hy : IsCompact Y)
    (hs : ∀ f ∈ X, ExistsThrough α f.val T) :
    ∃ Z : Set Smooth, IsCompact Z ∧ ∀ f ∈ X, ∀ g ∈ Y, ∀ B : ℝ,
      ∀ t : Icc 0 T, Clock.passiveHistory ha hu B hT (f,g) t ∈ Z := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hx
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hy
  let D (x : X) : SmoothStability.domain α T := ⟨x.val, hs _ x.property⟩
  have hd : Continuous D := continuous_subtypeVal.subtype_mk (fun x => hs _ x.property)
  let V (x : X × Y) := activePassive ha hu T (D x.1,x.2.val)
  have hv : Continuous V := (activePassive ha hu T).continuous.comp
    ((hd.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  let F (p : (X × Y) × Icc 0 T) := V p.1 p.2
  have hf : Continuous F := (hv.comp continuous_fst).eval continuous_snd
  refine ⟨range F,isCompact_range hf,?_⟩
  intro f h₁ g h₂ B t
  let x : X := ⟨f,h₁⟩
  let q := Clock.sigma_le ha hu B f hT.le
  let s := Clock.physicalTime ha hu B q t
  refine ⟨((x,⟨g,h₂⟩),s),Spatial.ext ?_⟩
  exact (Clock.clockPassive_physical (f := f) (R := T) ha hu B hT
    (SmoothStability.solves (D x)) q g t.property).symm

/-- The marked scalar uses the same velocity and the same clock as the
full datum. The set of marked labels need not be an initial segment. -/
def mark (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (s : Finset ℕ) (t : Icc 0 (Scales.T b)) : Smooth :=
  Clock.passiveHistory ha hu B (T_pos b) (datum n x,Schauder.assembled s x) t

theorem mark_sum (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (s : Finset ℕ) (t : Icc 0 (Scales.T b)) (z : Point) :
    (mark ha hu B n x s t).val z =
      ∑ i ∈ s, Schauder.amplitude x i * strip ha hu B (T_pos b) n x i t z := rfl

theorem mark_velocity (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (s : Finset ℕ) (t : Icc 0 (Scales.T b)) :
    Synthesis.velocity α (mark ha hu B n x s t).val = fun z =>
      ∑ i ∈ s, Schauder.amplitude x i •
        Synthesis.velocity α (strip ha hu B (T_pos b) n x i t) z := by
  obtain ⟨_,hv,hp,hl⟩ := StripLimit.velocity_sum_law hu s (Schauder.amplitude x)
    (fun i => strip ha hu B (T_pos b) n x i t)
    (fun i _ => strip_regular ha hu B (T_pos b) n x i t.property)
  have h := (mark ha hu B n x s t).regular
  exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hu h).continuous hv
    (Synthesis.velocity_periodic _ _) hp (Synthesis.velocity_law hu h) hl

theorem Survives.marked (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) :
    ∃ Z : Set Smooth, IsCompact Z ∧ ∀ (B : ℝ) (n : ℕ)
      (x : Domain α b first c C K) (s : Finset ℕ) (t : Icc 0 (Scales.T b)),
      mark ha hu B n x s t ∈ Z := by
  have compact := compact_candidates (zero_lt_one.trans ha) hb hf hc C K
  obtain ⟨Z,hZ,hm⟩ := compact_passives ha hu (T_pos b) compact compact h
  exact ⟨Z,hZ,fun B n x s t => hm _ (Schauder.assembled_mem (Finset.range (n+1)) x)
    _ (Schauder.assembled_mem s x) B t⟩

/-- A single gradient bound, without any dependence on either truncation. -/
theorem Survives.matrices (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) :
    ∃ M > 0, ∀ (B : ℝ) (n : ℕ) (x : Domain α b first c C K) (i : ℕ)
      (t : ℝ), t ∈ Icc 0 (Scales.T b) → ‖matrix ha hu B (T_pos b) n x i t‖ ≤ M := by
  obtain ⟨Z,hZ,hmem⟩ := h.marked ha hu hb hf hc
  let V (q : Smooth) := fderiv ℝ (Synthesis.velocity α q.val) 0
  have hV : Continuous V := (family_vector (continuous_drift hu)).deriv.continuous.comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨M,hM⟩ := hZ.bddAbove_image hV.norm.continuousOn
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro B n x i t ht
  let s := Finset.range (i+1)
  let r : Icc 0 (Scales.T b) := ⟨t,ht⟩
  have he : Causal.Observed.speed ha hu B (T_pos b) n x i t =
      Synthesis.velocity α (mark ha hu B n x s r).val :=
    (mark_velocity ha hu B n x s r).symm
  rw [matrix_speed ha hu B (T_pos b) n x i ht,he]
  exact (hM (mem_image_of_mem (fun q => ‖V q‖) (hmem B n x s r))).trans (le_max_right _ _)

end GsqgSingular.OldFlow
end
