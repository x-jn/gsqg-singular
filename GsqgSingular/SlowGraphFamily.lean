/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPacket
public import GsqgSingular.SlowGraphJoint
public import GsqgSingular.EarlyEnergyFamily

@[expose] public section

/-!
# A single continuous assignment for the early packets

Continuity holds first on the common time interval, before restricting
along the variable joining time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal EarlyEnergy PV.Convolution

variable {Z : Type*} [TopologicalSpace Z] {T U ε H l B R lo hi : ℝ} {m a n : ℕ}
    {p : Tuning} {P : Profile p.α ε m}
    {X : Z → ℝ → PreparedOld.Input p.α B l}

theorem continuous_slice (hX : Continuous fun z : Z × Time T => X z.1 z.2) (z : Z) :
    ContinuousOn (X z) (Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (hX.comp (continuous_const.prodMk continuous_id))

namespace Prepared
variable (h : Prepared P p.C H B lo hi R a l) (f : Family p H lo hi l T U Z)
    (ht : 0 < T) (hX : Continuous fun z : Z × Time T => X z.1 z.2)

def family (z : Z) := h.scalar (f.frame z) ht (continuous_slice hX z)

theorem family_inputs :
    Parameter.Inputs (fun z => frame (f.frame z) ht h.frequency)
      (fun z => path (continuous_slice hX z)) lo hi :=
  ⟨ht,continuous_const,continuous_const,f.continuous,
    ContinuousMap.continuous_of_continuous_uncurry _ hX,
    fun _ => f.frequency.1,fun _ => f.frequency.2⟩


private theorem normalized_of_joint (W : Z → Path)
    (hc : Continuous (fun z : (Z × Time T) × Point =>
      W z.1.1 z.1.2 z.2)) : f.Normalized W :=
  hc.comp ((f.index_cont.comp continuous_fst).prodMk continuous_snd)

private theorem normalized_jets_of_joint (W : Z → Path)
    (hc : EarlyProfile.CJets n (fun z : Z × Time T => W z.1 z.2)) :
    EarlyProfile.CJets n (fun z : Z × Icc (0:ℝ) 1 => W z.1 (f.S z.1 * z.2)) :=
  hc.reindex f.index_cont

private theorem terminal_jets_of_joint (W : Z → Path)
    (hc : EarlyProfile.CJets n (fun z : Z × Time T => W z.1 z.2)) :
    EarlyProfile.CJets n (fun z : Z => W z (f.S z)) :=
  hc.reindex (continuous_id.prodMk (f.duration.subtype_mk f.endTime))

variable [FirstCountableTopology Z] (hR : 1 ≤ R) (hm : m ≤ a)
include hR hm

theorem family_continuous : Continuous (fun z : (Z × Time T) × Point =>
    h.family f ht hX z.1.1 z.1.2 z.2) :=
  (Parameter.uncurry_continuous _).mp ((h.family_inputs f ht hX).joint_profile h hR hm)

theorem family_jets (hn : n+1 ≤ m) :
    EarlyProfile.CJets n (fun z : Z × Time T => h.family f ht hX z.1 z.2) :=
  (h.family_inputs f ht hX).joint_jets h hR hm hn

theorem family_normalized : f.Normalized (h.family f ht hX) :=
  normalized_of_joint f (h.family f ht hX) (h.family_continuous f ht hX hR hm)

theorem family_normalized_jets (hn : n+1 ≤ m) :
    EarlyProfile.CJets n (fun z : Z × Icc (0:ℝ) 1 =>
      h.family f ht hX z.1 (f.S z.1 * z.2)) :=
  normalized_jets_of_joint f (h.family f ht hX) (h.family_jets f ht hX hR hm hn)

theorem family_terminal_jets (hn : n+1 ≤ m) :
    EarlyProfile.CJets n (fun z : Z => h.family f ht hX z (f.S z)) :=
  terminal_jets_of_joint f (h.family f ht hX) (h.family_jets f ht hX hR hm hn)

omit hR hm in
theorem uniform_jets (p : Tuning) (P : Profile p.α ε m) (n : ℕ)
    (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi : ℝ) :
    ∀ᶠ l in atTop, ∀ {R a} (h : Prepared P p.C H B lo hi R a l)
      {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
      {T U} (f : Family p H lo hi l T U Z)
      (ht : 0 < T) {X : Z → ℝ → PreparedOld.Input p.α B l}
      (hX : Continuous fun z : Z × Time T => X z.1 z.2),
      EarlyProfile.CJets n (fun z : Z × Time T => h.family f ht hX z.1 z.2) := by
  filter_upwards [prepared (P.atOrder (Nat.succ_pos n)) (zero_lt_one.trans_le p.mass)
    hH hB hlo hi 1 (n+1)] with l h' R a h Z _ _ T U f ht X hX
  have he : h.family f ht hX = h'.family f ht hX :=
    funext fun z => h.same_scalar (f.frame z) ht (continuous_slice hX z) h' rfl rfl
  rw [he]
  exact h'.family_jets f ht hX le_rfl le_rfl le_rfl

end Prepared
end GsqgSingular.SlowGraph
