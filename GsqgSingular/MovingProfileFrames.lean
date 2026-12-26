/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergySelected
public import GsqgSingular.OldFlowCrossing

@[expose] public section

/-!
# Simultaneous frames and exterior inputs

Both the horizontal frequencies and the two exterior fields are
sampled using the time change selected by the old-field projection.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TrialUpdate (Domain packetRate)
open EarlyEnergy (Parameters FrameData Available youngPath)
open ClockContinuity (lam oldTime)
open PreparedYoung (spanBox rate)
open StripTimes (q exponent)
open OldFlow (Crossing)

variable {b τ first c C₀ B : ℝ} {cap : ℕ → ℝ} {n i m : ℕ} {a : Parameters}

abbrev RowFamily (a : Parameters) (b : ℝ) (i : ℕ) (X : Type) [TopologicalSpace X] :=
  EarlyEnergy.Family (a.tune 8) a.H a.lo a.hi (L b i) (T b) (H b i) X

def Timed (a : Parameters) (C₀ c τ b : ℝ) (m i : ℕ) {X : Type} [TopologicalSpace X]
    (Y : X → Stage b) (θ : X → Path)
    (P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))) (Z : RowFamily a b i X) :
    Prop :=
  let l := L b i
  let F := fun x => (Y x).F
  let v := fun x => (Y x).ref
  let J := q l * H b i
  (∀ x, (Z.frame x).Fitted (Y x) ∧ 0 < Z.S x ∧ Crossing a.α τ Z.f i (Y x) (Z.S x)) ∧
  PreparedOld.Paths a.C a.H m (fun x t => P (x,t)) (fun x t => lam Z.f F x t) ∧
  ClockContinuity.Coefficients a.α J Z.f (q l) F v Z.S ∧
  PreparedYoung.FullEstimate a.α J Z.f a.C a.H l m (16*packetRate a.α c) F Z.S θ ∧
  ∃ σ : X → spanBox l → Icc 0 (T b),
    (∀ x s, (σ x s : ℝ) = oldTime a.α J F Z.S x s) ∧
    Continuous (Function.uncurry σ) ∧
    PreparedOld.Paths a.C a.H m (fun x s => P (x,σ x s)) (rate a.α J Z.f l F Z.S)

set_option maxHeartbeats 900000 in
theorem frames {Y : Domain a.α b first c a.H cap → Stage b}
    {P : C(Domain a.α b first c a.H cap × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    (hs : Available a τ B n i m Y P) (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hY : FrameChain.Family Y) (had : ∀ x, (Y x).admissible c a.H τ i)
    (f : ℝ) (hf : f ∈ Icc a.lo a.hi) :
    ∃ Z : RowFamily a b i (Domain a.α b first c a.H cap), Z.f = f ∧
      Timed a C₀ c τ b m i Y (youngPath a B n i Y) P Z := by
  obtain ⟨hold,t,σ,hcross,hk,hσ,hσcont,hy,hold'⟩ := hs.both f hf
  have hj (z) := (hcross z).2.1
  have hwindow (z) := (hcross z).1
  let Z := EarlyEnergy.Family.fromClock (a.tune 8) hY had hb ht ht' hf hwindow hj hk
  have hi := EarlyEnergy.Family.interval hb ht ht' had hwindow
  refine ⟨Z,rfl,?_,hold,hk,hy,σ,hσ,hσcont,hold'⟩
  intro z
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,(hi z).1,hwindow z,?_⟩
  rw [← PacketBudget.q_scales]
  exact hj z

theorem Timed.frequency {X : Type} [TopologicalSpace X]
    {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {Z : RowFamily a b i X} (h : Timed a C₀ c τ b m i Y θ P Z) (z : X) :
    (Z.frame z).lam = TimeChange.freq Z.f (T b) (Y z).F.g := by
  rw [FrameData.lam,(h.1 z).1.stretch,(h.1 z).1.time]; rfl

end GsqgSingular.MovingProfile
end
