/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRaw
public import GsqgSingular.TrialChoiceFramed
public import GsqgSingular.EarlyEnergyRun
public import GsqgSingular.LateIterationDeriv
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# Compatibility of the late endpoints and the moving graph

The Fourier sequence in the time continuity statement is the
differentiated final row of the same finite iteration as the two
pointwise tests. The observation order and the iteration order
may differ.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters Selected project youngPath)
open EarlyEnergy.Stream.Joining (Run)
open LateGraph (Moving)
open LateIteration (Tracked)
open PacketBudget (rounds mass)
open TrialUpdate (Domain)
open TrialChoice (admissibleTimes)
open TimeChange (freq clock)
open StripTimes (q)
open SlowGraph (Profile Prepared continuous_slice)

set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {e N₀ C H α : ℝ} {w p N : ℕ} {D : Moving}

def atEnd (s : Run α e C H N₀ D w p) :=
  s.scheme.run s.row (rounds (mass C N₀))

def LatticeRows (a : Parameters) (c C' τ e κ K : ℝ) (φ : ℝ → ℝ) (m : ℕ)
    (P₀ : Profile a.α e N) (A : ℕ → ℝ) (w p b₁ b₂ : ℕ) (hr : a.c ≤ 1) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ (Dg Q₀ R : ℝ) (j : ℕ) (B₀ r : ℕ → ℝ),
    1 ≤ Dg ∧ 1 ≤ Q₀ ∧ 1 ≤ R ∧ N ≤ j ∧ (∀ k, 0 ≤ B₀ k) ∧
    ∀ᶠ b : ℝ in atTop, ∀ {first B : ℝ} {cap : ℕ → ℝ} {n i : ℕ}
      {Y : Domain a.α b first c a.H cap → Stage b}
      {P : C(Domain a.α b first c a.H cap × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))},
      0 < first → first ≤ 1 → L b 0 ^ (-TrialChoice.price a.α) ≤ first ^ a.α →
      0 < B → i < n → FrameChain.Family Y → ∀ had : ∀ x, (Y x).admissible c a.H τ i,
      Selected a C' τ B n i m Y P →
      ∀ h : Prepared P₀ a.C a.H C₀ a.lo a.hi R j (L b i),
      let X := Domain a.α b first c a.H cap
      ∃ f : ℝ, ∃ hf : f ∈ Icc a.lo a.hi, ∀ F : RowFamily a b i X, ∀ eq : F.f = f,
        ∀ ht : Timed a C₀ c τ b m i Y (youngPath a B n i Y) P F,
        ∀ hb : admissibleTimes a c τ b,
        let hP := EarlyEnergy.project_cont P
        let Wb := h.family F (T_pos b) hP
        let Zb := fun x => h.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x)
        let lam := fun x => TimeChange.freq F.f (T b) (Y x).F.g
        let M := hb.motion had (eq.symm ▸ hf) ht hr
        ∃ s : ∀ x : X, Run a.α e a.C a.H (L b i) ((M x).clock a.α b₁ b₂) w p,
          (∀ x, (s x).clock = clock (T b) ((Y x).speed a.α i)) ∧
          Tracked (Icc (-(q (L b i)^2)) 0) (Q := fun x => (M x).clock a.α b₁ b₂)
            (fun x => (atEnd (s x)).v) ∧
          ∀ x, (atEnd (s x)).Derivatives ∧
               LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) φ i (Y x) (project P x)
                 (youngPath a B n i Y x) ((s x).graph (Zb x)) (Zb x) ∧
               InitialInput a e (L b i) (F.S x) φ A B₀ r (Wb x)
                 ((s x).profile (Zb x) φ (lam x))

end GsqgSingular.MovingProfile
end
