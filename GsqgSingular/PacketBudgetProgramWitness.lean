/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetProgram

@[expose] public section

/-!
# The extracted source and its linear response in one program

All parameters up to the frozen cells precede the precision request.
The derivative and primitive returned by the inverse solve the
finite horizontal problem for this contribution to the residual.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter Set StripTimes MeasureTheory
open Horizontal.Capped (coeff)
open LateIteration (Tracked)
open LateGraph (Motion observation)
open TrialChoice (Program truncation clockPower energyOrder jetOrder)
open Propagator (StripProfile)
open Band (density)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {α H C : ℝ}

theorem program_witness (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (s : Band.Scales (α-1) R ε),
      have _hprob := w.bump.probability
      ∃ d > 0, ∃ T : ℕ → ℝ, ∀ c ∈ Ioc (0:ℝ) 1, ∃ Z : Program w s c d T,
        ∀ σ η : ℝ, 0 < η → ∀ᶠ l : ℝ in atTop, Nonempty (Z.Cell l) ∧ ∀ W : Z.Cell l,
          ∃ (A : Motion (nextScale l) (clockPower α))
            (hZ : ∀ i k, Carrier.Regular ε (W.Z i k)),
            A.f = W.l ∧ A.c₀ = c ∧
            let M := submotion A α
            (∃ x y, (M x).s = A.s ∧ (M x).s < (M y).s) ∧
            ∃! U : ∀ x, LayerWork (packetClock α (M x)) l H C ε 14,
              Tracked (Icc A.s 0) U ∧ ∀ x,
                IsResidual w (by decide) Z.profile H C (truncation α) hZ
                  (M x) (energyOrder α) (jetOrder α) (U x) ∧
                (packetClock α (M x)).Y (observation w s 14) (U x) ≤ η * q l ^ σ ∧
                Responded W (M x) (U x) (η * q l ^ σ) := by
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have s := h ε hε le_rfl
  let w : StripProfile α ε φ := ⟨ha,hu,hφ,s.pos,s.thin⟩
  let := w.bump.probability
  obtain ⟨d,hd,T,hT⟩ := TrialChoice.programs w s
  refine ⟨R,ε,φ,w,s,d,hd,T,?_⟩
  intro c hc
  obtain ⟨Z⟩ := hT c hc
  refine ⟨Z,?_⟩
  intro σ η hη
  filter_upwards [program_extraction.{0} Z hH hC σ hη] with l he
  refine ⟨he.1,fun W => ?_⟩
  obtain ⟨⟨A,hf,hc'⟩,hZ,hw⟩ := he.2 W
  obtain ⟨z,hz,hv⟩ := exists_between A.law.start
  exact ⟨A,hZ,hf,hc',⟨⟨A.s,le_rfl,A.law.start⟩,⟨z,hz.le,hv⟩,rfl,hz⟩,
    hw (submotion_parametric A α) (fun _ => hf) (fun _ => hc')⟩

end GsqgSingular.PacketBudget
