/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierInput
public import GsqgSingular.PacketBudgetPath

@[expose] public section

/-!
# Continuous commutator terms for the finite wave

Continuity is in the complete vertical jet norm, including its
highest derivative. No time derivatives of the scale are used.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple ProfileJet greenConstant)

variable {S : Type*} [TopologicalSpace S] {p m : ℕ} {α ε ω Q d : ℝ}
    {φ χ : ℝ → ℝ} {Z : Carrier.Coeff} {σ r : S → ℝ}

theorem packet_word_continuous [FirstCountableTopology S] (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (hm : 0 < m) (hQ : ProfileJet ε m (fun y => (GraphLevel.signedDensity φ y:ℂ)) Q)
    (hχ : Measurable χ) (hb : ∀ s, |χ s| ≤ 1) (d : ℝ) (p : ℕ)
    (hσ : ∀ t, 0 ≤ σ t) (hr : ∀ t, 0 < r t)
    (hsc : Continuous σ) (hrc : Continuous r) (G : Grid) (C : ℤ → ℂ)
    (z : ShiftWord (Pair p)) :
    Continuous (X := S) (Y := Jet (domain ε) m) (fun t => commTerm (packetTable H hZ hm hQ hχ hb d p (hσ t) (r t))
      G C (pairDegree p) (r t) z) := by
  let D : KernelData ε m := ⟨α,greenConstant α,Q,fun s => χ (s/d),
    fun y => (GraphLevel.signedDensity φ y:ℂ),H.ha,H.hb,
    (GraphKernel.greenConstant_pos H.ha H.hb).le,H.small,H.upper,hm,
    hχ.comp (measurable_id.div_const d),fun _ => hb _,hQ⟩
  let k := fun i : Pair p => (i.val.2:ℝ)
  let U := fun t (i : Pair p) =>
    (r t:ℂ)^(i.val.1) • Carrier.Lift.jet m (hZ i.val.1 i.val.2)
  have hU (i : Pair p) : Continuous (fun t => U t i) :=
    ((Complex.continuous_ofReal.comp hrc).pow _).smul continuous_const
  exact comm_continuous D hσ k U hsc hU hr hrc G C (pairDegree p) z

end GsqgSingular.PacketBudget
