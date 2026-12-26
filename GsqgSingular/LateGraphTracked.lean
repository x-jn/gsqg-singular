/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphDominated
public import GsqgSingular.LateGraphTerminal
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# Dependence of the linear graph operators on the moving clock

The path at each frequency is transported to the common interval by
constant extension on the left. Only local bounds in the motion
parameter are needed. There is no assumption on the parameter space
beyond its topology.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateGraph.Moving
open Horizontal VerticalJet Capped LateIteration

variable {I : Set ℝ} [CompactSpace I] {E : Set ℝ} [CompactSpace E]
  {G : Grid} {K C ε : ℝ} {m : ℕ} {Z : Type*} [TopologicalSpace Z]

namespace Diagonal

theorem pad_entry {P : Moving} (F : Diagonal P E m) (u : P.Paths G K E m) (j : ℤ)
    (I : Set ℝ) [CompactSpace I] :
    entry (pad I (F.act G K u)) j ≤ F.cost * entry (pad I u) j := by
  rw [entry,entry,pad_coeff,pad_coeff,F.coefficient]
  refine Weights.envelope_le _ _ _ (mul_nonneg F.nonneg (weight_nonneg ..)) fun t => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Weights.le_envelope (atFreq (uniform I) 0 (G.freq j)) (G.freq j)
      ((coeff u j).comp (clamp I P)) t) F.nonneg)
  rw [mul_left_comm F.cost]
  exact mul_le_mul_of_nonneg_left
    (F.bound (G.freq j) (coeff u j) (clamp I P t))
    ((atFreq (uniform I) 0 (G.freq j)).factor_pos (G.freq j) t).le

theorem tracked {P : Z → Moving} (F : ∀ z, Diagonal (P z) E m)
    {u : ∀ z, (P z).Paths G K E m} (h : Tracked I u)
    (hc : ∀ j, Continuous fun z => ((F z).atMode (G.freq j) (coeff (u z) j)).comp
      (clamp I (P z)))
    (hb : ∀ z, ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 z, (F a).cost ≤ C) :
    Tracked I (fun z => (F z).act G K (u z)) := by
  unfold Tracked at h ⊢
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨C,hC,hb'⟩ := hb z
  refine dominated_at (u := fun a => pad I (u a))
    (v := fun a => pad I ((F a).act G K (u a))) (h.continuousAt (x := z)) ?_ hC ?_
  · intro j
    simp only [pad_coeff,coefficient]
    exact hc j
  filter_upwards [hb'] with a ha j
  exact ((F a).pad_entry (u a) j I).trans
    (mul_le_mul_of_nonneg_right ha (entry_nonneg _ _))

end Diagonal

namespace Stretch

private theorem continuous_pair {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] (F : (r : ℝ) → 0 ≤ r → X → Y)
    (h : ∀ (T : Type) [TopologicalSpace T] [FirstCountableTopology T],
      ∀ (g : T → ℝ) (v : T → X), Continuous g → ∀ h₀ : (∀ t, 0 ≤ g t), Continuous v →
        Continuous fun t => F (g t) (h₀ t) (v t))
    {f : Z → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    {u : Z → X} (hu : Continuous u) :
    Continuous fun z => F (f z) (hp z) (u z) := by
  have hc := h (Ici (0:ℝ) × X) (fun t => t.1.val) Prod.snd
    (continuous_subtypeVal.comp continuous_fst) (fun t => t.1.property) continuous_snd
  exact hc.comp ((hf.subtype_mk hp).prodMk hu)

theorem continuous_result (D : KernelData ε m) (k : ℝ)
    {f : Z → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    {u : Z → Jet (domain ε) m} (hu : Continuous u) :
    Continuous (fun z => D.result (hp z) (fun _ : Fin 1 => k) (fun _ => u z)) := by
  refine continuous_pair (fun r hr x =>
    D.result (ω := r) hr (fun _ : Fin 1 => k) (fun _ => x)) ?_ hf hp hu
  intro T _ _ g v hg hn hv
  exact D.output_continuous hg hn (continuous_const (y := fun _ : Fin 1 => k))
    (u := fun t => fun _ => v t) (continuous_pi fun _ => hv)

variable {P : Z → Moving} {S : ∀ z, Stretch (P z)} {B : ∀ z, Path (P z) ε m}
  (D : KernelData ε m)

theorem continuous_path (hS : Continuous fun z => (S z).lam.comp (clamp I (P z)))
    (hB : Continuous fun z => (B z).comp (clamp I (P z)))
    (k : ℝ) {u : ∀ z, Path (P z) ε m}
    (hu : Continuous fun z => (u z).comp (clamp I (P z))) :
    Continuous fun z => (((S z).operator D (B z)).atMode k (u z)).comp (clamp I (P z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let L := fun p : Z × I => (S p.1).lam (clamp I (P p.1) p.2)
  let X := fun p : Z × I => u p.1 (clamp I (P p.1) p.2)
  let Y := fun p : Z × I => B p.1 (clamp I (P p.1) p.2)
  have hl : Continuous L := (hS.comp continuous_fst).eval continuous_snd
  have hx : Continuous X := (hu.comp continuous_fst).eval continuous_snd
  have hy : Continuous Y := (hB.comp continuous_fst).eval continuous_snd
  have hp (p : Z × I) : 0 ≤ L p := ((S p.1).pos _).le
  have h₁ := continuous_result D k hl hp hx
  have h₂ := ((prodCLM (domain ε) m).continuous.comp hy).clm_apply hx
  refine (h₁.sub h₂).congr ?_
  rintro ⟨z,t⟩
  exact ((S z).operator_at D (B z) k (u z) (clamp I (P z) t) |>.trans
    (congrArg (fun q => q - prodCLM (domain ε) m (Y (z,t)) (X (z,t)))
      ((S z).kernel_at D k (u z) (clamp I (P z) t)))).symm

theorem tracked_operator (hS : Continuous fun z => (S z).lam.comp (clamp I (P z)))
    (hB : Continuous fun z => (B z).comp (clamp I (P z)))
    (hb : ∀ z, ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 z, ((S a).operator D (B a)).cost ≤ C)
    {u : ∀ z, (P z).Paths G K (domain ε) m} (hu : Tracked I u) :
    Tracked I (fun z => ((S z).operator D (B z)).act G K (u z)) := by
  refine Diagonal.tracked (fun z => (S z).operator D (B z)) hu ?_ hb
  intro j
  refine continuous_path D hS hB (G.freq j) (u := fun z => coeff (u z) j) ?_
  simp_rw [← pad_coeff]
  exact (atIndex G 0 (uniform I) (domain ε) m j).continuous.comp hu

end Stretch
end GsqgSingular.LateGraph.Moving
