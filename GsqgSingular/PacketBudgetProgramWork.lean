/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetProgramChange

@[expose] public section

/-!
# A common precision for the graph, primitive and velocity

The three differences below are computed with the same projection
on both inputs. They obey the stated bounds for every admissible
selection, including the primitive at the zero horizontal frequency.
The order of the loss is uniform on the entire tuned interval.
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

universe u

variable {α ε R H C c d l η : ℝ} {φ : ℝ → ℝ} {T : ℕ → ℝ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {s : Band.Scales (α-1) R ε}
    {Z : Program w s c d T}

def Perturbs (W : Z.Cell l) (A : Motion (nextScale l) (clockPower α))
    (U : LayerWork (packetClock α A) l H C ε 14) (v : ℝ) : Prop :=
  let b := energyOrder α
  let j := jetOrder α
  let hm : 0 < (14:ℕ) := by decide
  let hK : 0 ≤ cap C l := sq_nonneg _
  let O := observation w s 14
  let P := packetClock α A
  (∃ F, A.Solver w s 14 b j Z.C W.proj W.dir F) ∧
  ∀ F, ∀ p : A.Solver w s 14 b j Z.C W.proj W.dir F,
    ∀ N : LayerWork P l H C ε 14,
      let X := p.pickGraph hm Z.profile hK (U+N) - p.pickGraph hm Z.profile hK N
      let V := p.pick hm Z.profile hK (U+N) - p.pick hm Z.profile hK N
      let D := p.pickVelocity hm Z.profile hK (U+N) - p.pickVelocity hm Z.profile hK N
      A.Solution w hm Z.profile b j O U V X (Motion.price φ α 14 Z.C) ∧
      A.right w hm Z.profile b j U X = D ∧
      (P.Z O).mass X ≤ v ∧ P.workMass V + P.workMass D ≤ v

theorem every_response (Z : Program w s c d T) :
    ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, ∀ (W : Z.Cell l)
      (A : Motion (nextScale l) (clockPower α)), A.f = W.l →
      ∀ (H C : ℝ) (U : LayerWork (packetClock α A) l H C ε 14) (v : ℝ),
        q l ^ n * (packetClock α A).Y (observation w s 14) U ≤ v →
        Perturbs (Z := Z) W A U v := by
  let I : LateGraph.Range := ⟨FirstProfile.bottom α w.bump,FirstProfile.threshold α w.bump,
    FirstProfile.bottom_pos s w.bump,FirstProfile.interval s w.bump⟩
  have hprice := Motion.price_nonneg φ α 14 Z.C
  obtain ⟨n₁,h₁⟩ := I.bound_const (E := clockPower α) hprice
  obtain ⟨n₂,h₂⟩ := I.bound_pair (E := clockPower α) w (by decide : 0 < 14) Z.profile
    (energyOrder α) (jetOrder α) hprice
  refine ⟨max n₁ n₂,?_⟩
  filter_upwards [h₁,h₂] with l hg hv W A hf H C U v hy
  have hA : A.f ∈ Icc I.lo I.hi := hf.symm ▸ W.freq
  have hY := (packetClock α A).Y_nonneg (observation w s 14) U
  have hG := (hg A hA).2.trans (pow_le_pow_right₀ (q_ge_one l) (le_max_left n₁ n₂))
  have hV := (hv A hA).2.trans (pow_le_pow_right₀ (q_ge_one l) (le_max_right n₁ n₂))
  unfold Perturbs
  intro b j hm hK O P
  refine ⟨W.solvers A hf,?_⟩
  intro F p N X V D
  obtain ⟨hX,hd⟩ := selected_change p hm Z.profile hK U N
  refine ⟨hX,hd,hX.graph.trans ((mul_le_mul_of_nonneg_right hG hY).trans hy),?_⟩
  change A.right w hm Z.profile b j U X = D at hd
  rw [← hd]
  exact hX.work.trans ((mul_le_mul_of_nonneg_right hV hY).trans hy)

theorem program_work (Z : Program w s c d T)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (σ : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, Nonempty (Z.Cell l) ∧ ∀ W : Z.Cell l,
      (∃ A : Motion (nextScale l) (clockPower α), A.f = W.l ∧ A.c₀ = c) ∧
      ∃ hZ : ∀ i k, Carrier.Regular ε (W.Z i k),
        ∀ {X : Type u} [TopologicalSpace X] {a : ℝ}
          {M : X → Motion (nextScale l) (clockPower α)},
          Motion.Parametric M a → (∀ x, (M x).f = W.l) → (∀ x, (M x).c₀ = c) →
          ∃! U : ∀ x, LayerWork (packetClock α (M x)) l H C ε 14,
            Tracked (Icc a 0) U ∧ ∀ x,
              IsResidual w (by decide) Z.profile H C (truncation α) hZ
                (M x) (energyOrder α) (jetOrder α) (U x) ∧
              (packetClock α (M x)).Y (observation w s 14) (U x) ≤ η * q l ^ σ ∧
              Perturbs (Z := Z) W (M x) (U x) (η * q l ^ σ) := by
  obtain ⟨n,h⟩ := every_response Z
  filter_upwards [program_extraction.{u} Z hH hC (σ - n) hη,h] with l he hr
  refine ⟨he.1,fun W => ⟨(he.2 W).1,?_⟩⟩
  obtain ⟨hZ,hu⟩ := (he.2 W).2
  refine ⟨hZ,?_⟩
  intro X _ a M hM hf hc
  obtain ⟨U,hU,_⟩ := hu hM hf hc
  have hsmall : η * q l ^ (σ - (n:ℝ)) ≤ η * q l ^ σ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q_ge_one l)
      (sub_le_self _ (Nat.cast_nonneg _))) hη.le
  have heq : q l ^ n * (η * q l ^ (σ - (n:ℝ))) = η * q l ^ σ := by
    rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add (q_pos l),
      show (n:ℝ) + (σ - n) = σ by ring]
  refine ⟨U,⟨hU.1,fun x => ⟨(hU.2 x).1,((hU.2 x).2.1.trans hsmall),?_⟩⟩,?_⟩
  · exact hr W (M x) (hf x) H C (U x) _
      ((mul_le_mul_of_nonneg_left (hU.2 x).2.1 (pow_nonneg (q_pos l).le n)).trans_eq heq)
  · intro V hv
    funext x
    exact residual_unique (hv.2 x).1.2.2 (hU.2 x).1.2.2
end GsqgSingular.PacketBudget
