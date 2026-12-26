/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationRow
public import GsqgSingular.LateIterationBand
public import GsqgSingular.PacketBudget

@[expose] public section

/-!
# Exact residual on the capped lattice

The identity keeps the unprojected part of each source. Without a
support hypothesis there is a second term from clipping the source.
The iteration for the next right hand side contains neither term.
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

variable {P : Moving} {G : Grid} {K Δ B c : ℝ} {hK : 0 ≤ K}
    {E : Set ℝ} [CompactSpace E] {m n i : ℕ}

theorem clock_window (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c)
    (u : P.Paths G K E m) (σ : C(P.Time,ℂ)) :
    (clock G (ENNReal.ofReal K) P.W E m σ).map (window hK Δ i u) =
      window hK Δ i ((clock G (ENNReal.ofReal K) P.W E m σ).map u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [clock_coeff]
  have h₁ := (ContinuousMap.evalCLM ℂ t).hasSum
    ((P.admissible hK).mask_coeff hb.summable u j)
  have h₂ := (ContinuousMap.evalCLM ℂ t).hasSum
    ((P.admissible hK).mask_coeff hb.summable
      ((clock G (ENNReal.ofReal K) P.W E m σ).map u) j)
  refine (h₁.const_smul (σ t)).unique (h₂.congr_fun ?_)
  intro k
  simp only [ContinuousMap.evalCLM_apply,smul_apply,clock_coeff]
  exact smul_comm _ _ _

namespace Scheme

variable (S : Scheme P G E m hK Δ)

def divide := (clock G (ENNReal.ofReal K) P.W E m
  (reciprocal S.scale.lam S.scale.pos)).map

def residual (r : Row P G K E m) := S.potential r.v - S.divide r.d

def initial (u v d : P.Paths G K E m) : Row P G K E m :=
  ⟨u,v,d,S.potential v - S.divide d⟩

def missed (i : ℕ) (f : P.Paths G K E m) :=
  f - window hK Δ (i+1) (low f)

theorem divide_rhs (f : P.Paths G K E m) :
    S.divide (S.rhs f) = S.full.act G K (S.X f) + low f := by
  let v := S.full.act G K (S.X f) + low f
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  unfold divide rhs Moving.Stretch.velocity
  rw [clock_coeff,clock_coeff]
  change ((S.scale.lam t:ℂ)⁻¹) • ((S.scale.lam t:ℂ) • coeff v j t) = _
  exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (S.scale.pos t).ne') _

theorem divide_step (hb : CutBound G Δ (i+1) m K P.base B c)
    (r : Row P G K E m) :
    S.divide (S.run r (i+1)).d = S.divide (S.run r i).d +
      (window hK Δ (i+1) (S.full.act G K (S.X (S.run r i).f)) +
        window hK Δ (i+1) (low (S.run r i).f)) := by
  rw [(S.update r i).2.2,map_add]
  congr 1
  rw [divide,clock_window hK hb]
  change window hK Δ (i+1) (S.divide (S.rhs (S.run r i).f)) = _
  rw [S.divide_rhs,window,map_add]
  rfl

theorem residual_step (hb : CutBound G Δ (i+1) m K P.base B c) (r : Row P G K E m) :
    S.residual (S.run r (i+1)) - S.residual (S.run r i) =
      (S.run r (i+1)).f - (S.run r i).f + missed (hK := hK) (Δ := Δ) i (S.run r i).f := by
  rw [residual,residual,S.divide_step hb,S.source,missed]
  abel

theorem residual_sum (hb : ∀ i < n, CutBound G Δ (i+1) m K P.base B c)
    (r : Row P G K E m) (hr : S.residual r = r.f) :
    S.residual (S.run r n) = (S.run r n).f +
      ∑ i ∈ Finset.range n, missed (hK := hK) (Δ := Δ) i (S.run r i).f :=
  PacketBudget.discarded_identity (R := fun i => S.residual (S.run r i))
    (F := fun i => (S.run r i).f)
    (D := fun i => missed (hK := hK) (Δ := Δ) i (S.run r i).f)
    (n := n) hr (fun i hi => S.residual_step (hb i hi) r)

theorem missed_of_support (f : P.Paths G K E m) (h : window hK Δ (i+1) f = f) :
    missed (hK := hK) (Δ := Δ) i f = window hK Δ (i+1) (f - low f) := by
  unfold missed
  unfold window at h ⊢
  rw [map_sub,h]

end Scheme
end GsqgSingular.LateIteration
