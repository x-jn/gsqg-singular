/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationBall
public import GsqgSingular.LateIterationParity

@[expose] public section

/-!
# Parity and reality through every finite step

The local horizontal correction differentiates both factors in the
windowed primitive. The derivative of the window accounts for the
opposite sign in its second summand.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open PacketBudget

variable {P : Moving} {G : Grid} {K Δ B c ε R : ℝ} {hK : 0 ≤ K}
    {m n i : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def Row.Reflects (r : Row P G K (domain ε) m) : Prop :=
  Parity 1 r.u ∧ Parity (-1) r.v ∧ Parity 1 r.d ∧ Parity 1 r.f

theorem parity_localDx {u v : P.Paths G K (domain ε) m}
    (hu : Parity 1 u) (hv : Parity (-1) v) (hK : 0 ≤ K)
    (hb : CutBound G Δ i m K P.base B c) :
    Parity (-1) (Moving.localDx hK Δ i u v) :=
  (hv.window hK hb).add (hu.window_dx hK hb)

namespace Scheme
variable (S : Scheme P G (domain ε) m hK Δ) (O : Observation (domain ε) m H)
    (r : Row P G K (domain ε) m)

theorem reflects
    (hinit : r.Reflects)
    (hb : ∀ i < n, CutBound G Δ (i+1) m K P.base B c)
    (hball : ∀ i ≤ n, S.offset O r i ≤ R)
    (hsel : ∀ f : P.Paths G K (domain ε) m, Parity 1 f → Parity 1 (S.V f) ∧ Parity (-1) (S.X f) ∧ Parity 1 (S.rhs f))
    (hcut : ∀ v : P.Paths G K (domain ε) m, Parity (-1) v → Parity 1 (S.cut.act G K v))
    (hfull : ∀ v : P.Paths G K (domain ε) m, Parity (-1) v → Parity 1 (S.full.act G K v))
    (hNL : ∀ v : P.Paths G K (domain ε) m, (P.Z O).mass (v - r.v) ≤ R →
      Parity (-1) v → Parity 1 (S.N v)) :
    ∀ i ≤ n, (S.run r i).Reflects := by
  intro i
  induction i with
  | zero => exact fun _ => hinit
  | succ i ih =>
    intro hi
    have hi₀ := Nat.le_of_succ_le hi
    obtain ⟨hu,hv,hd,hf⟩ := ih hi₀
    obtain ⟨hU,hX,hD⟩ := hsel _ hf
    have hη := hb i hi
    have hz : Parity (-1) (S.correction i (S.run r i).f) :=
      parity_localDx hU hX hK hη
    have hv' : Parity (-1) (S.run r (i+1)).v := hv.add hz
    have h₁ := hNL _ (hball _ hi) hv'
    have h₂ := hNL _ (hball _ hi₀) hv
    have h₃ : Parity 1 (S.commutator i (S.run r i).f) :=
      (hcut _ hz).sub ((hfull _ hX).window hK hη)
    exact ⟨hu.add (hU.window hK hη),hv',hd.add (hD.window hK hη),h₃.add (h₁.sub h₂)⟩

end Scheme
end GsqgSingular.LateIteration
