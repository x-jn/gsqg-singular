/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileMotion
public import GsqgSingular.LateProfileSpan
public import GsqgSingular.LateProfileSeedData
public import GsqgSingular.TrialChoiceRun
public import GsqgSingular.LateIterationResponses
public import GsqgSingular.LateIterationDeriv

@[expose] public section

/-!
# Uniform comparison on the selected program

The small graph uses the last row of the actual iteration. Its seed
is evaluated with the restricted principal trajectory and the same
harmonic coefficients as the primitive in the initial trace.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500
open Set Filter MeasureTheory
open scoped ENNReal
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.Capped Propagator LateGraph
open LateProfile.Lattice
open LateProfile.Plane (copy Overlap)
open StripTimes PacketBudget
open Band (density)
open GraphLevel (Event)
open GraphLevel.Estimates (Bounded domain rescale)
open LateIteration (Controlled)

variable {α e R c₀ η M H : ℝ} {φ : ℝ → ℝ}
    {J : ℕ → ℝ} {w : StripProfile α e φ} {σ : Band.Scales (α-1) R e}
    [IsProbabilityMeasure (density φ)]

theorem selected_price (Z : Program w σ c₀ η J)
    (ha : 1 < α) (hu : α < 2) (hM : 0 < M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {I : Type} [TopologicalSpace I] {W : Z.Cell l}
        {D : I → Motion (nextScale l) (clockPower α)}
        (v : Responses W D) (x : I) (τ : ℝ → ℝ) (f : Column α e (D x) H M)
        (Bhat : C((clockAt (D x)).Time,ℝ))
        (E₀ E₁ : Column α e (D x) H M → Column α e (D x) H M)
        {gain a t : ℝ} {b : Event → ℝ},
        let P := clockAt (D x)
        let N := rounds (mass M l)
        let y := v.run x H M τ f Bhat E₀ E₁
        let Y := y.scheme.run y.row N
        Controlled y.scheme (observation w σ 14) y.row (ballPower α 14) gain →
        Y.Derivatives → ∀ hs : τ t ∈ Icc P.a 0,
        ((D x).stretch α (energyOrder α) (jetOrder α)).lam ⟨τ t,hs⟩ = a →
        Bounded (domain e) 14 (2^14*epsilon l^3) (rescale b t a) →
        FinalBounds e l C (centerSpan α l) 14 P ⟨τ t,hs⟩
          (rescale (y.graph b) t a) (principal a (P.r (τ t)) W.f) ∧
        (∀ {I : Set ℝ} {r : ℝ}, Overlap e I r ((grid H l).period/2) (y.graph b) b →
          r < (grid H l).period/2 → t ∈ I →
          FinalBounds e l C (centerSpan α l) 14 P ⟨τ t,hs⟩
            (rescale (copy ((grid H l).period/2) (y.graph b) b) t a)
            (principal a (P.r (τ t)) W.f)) := by
  let R₀ := tunedRange w σ
  have hR : 1 ≤ R₀.hi + 1 := le_add_of_nonneg_left (R₀.pos.le.trans R₀.upper)
  let A := clockPower α
  let b := energyOrder α
  let c := jetOrder α
  obtain ⟨B,hB,δ,_,hcut⟩ := motion_cells R₀ ha hu hH hM A b c 14
  obtain ⟨C,hC,hseed⟩ := physical_seed ha hu w.bump w.width w.thin hR hB.le
    (le_max_left 0 (J 15)) Z.nonneg (by decide : 1 ≤ 14) R₀.hi
  refine ⟨C,hC,?_⟩
  filter_upwards [hcut,hseed Z.rate.1 (waveCost α) ⌈A⌉₊,
    estimate Z.rate.1 hR (by decide : 1 ≤ 14) (zero_le_one.trans hC)
      (le_refl (ballPower α 14)) ⌈A⌉₊ c,
    spatial_copy (zero_le_one.trans hC) 14,central_room ha (R₀.hi+1)] with
    l hcut' hseed' hgraph hcopy hcore
  intro I _ W D v x τ f Bhat E₀ E₁ gain a t bg P N y Y hball hd hs hFreq hbg
  have hf := v.interval x
  obtain ⟨hroom,hcell⟩ := hcut' (D x) hf
  have hr : P.r₀ = start l := Carrier.Principal.terminal (D x) b c α
  have ht : c₀*nextScale l ≤ P.h*P.S := by
    rw [show P.h*P.S = (D x).c₀*nextScale l from (D x).growth_duration α b c,v.rate_eq]
  obtain ⟨hFreq₀,hFreq₁⟩ := motion_window R₀ (D x) hf α b c (s := τ t) hs a hFreq
  have hG : LateProfile.Primitive.radius (radius α 30 l) 0 < (grid H l).period/2 := by
    have hΔ := radius_pos α 30 l
    exact ((LateProfile.Primitive.radius_mono hΔ (Nat.zero_le _)).trans
      (LateProfile.Primitive.radius_le_edge hΔ _)).trans_lt hroom
  have hW := W.on_motion (D x) (v.freq x)
  let hmn : 0+14 ≤ 15 := by decide
  let R₁ := hW.2.2.2.1
  let G := grid H l
  let K := cap M l
  let s : P.Time := ⟨τ t,hs⟩
  have hZ₀ := Carrier.Lift.Allowance.shell_evaluates P G K 14 (truncation α) R₁.regular s
  have hP₀ := Carrier.Lift.Allowance.shell_evaluates P G K 14 (truncation α)
    (R₁.prim_regular hW.1) s
  have hh := hseed' (σ := τ) (t := t) (P := P)
    (cap_nonneg M l) rfl hr ht (hf.2.trans (le_add_of_nonneg_right zero_le_one))
    (hcell 0 (Nat.zero_le _)) hG R₁ hW.1 hW.2.1 (D x).freq hf.2 hW.2.2.2.2
    ((v.bounds x).1.lower hmn) ((Carrier.Principal.down_value hmn W.u).trans W.zero)
    ((VerticalJet.norm_shiftLinear_le _ 15 hmn W.u).trans
      (W.size.trans (le_max_right _ _))) hs hZ₀ hP₀ hFreq₀ hFreq₁
  have hout := hgraph P rfl rfl rfl hr ht (σ := τ) (t := t)
    (u := Y.u) (v := Y.v) (f := y.row.v) (O := observation w σ 14)
    w.width w.thin hs hd.1 (hball N le_rfl).1 hFreq₀ hFreq₁ hbg hh
  refine ⟨hout,?_⟩
  intro I' r ho hr ht'
  refine hcopy ho hr ht' (fun h => ?_) hbg hout
  refine (hcore a (hFreq₁ h)).trans_le (le_trans ?_ hG.le)
  unfold LateProfile.Primitive.radius
  linarith only [radius_pos α 30 l]

end GsqgSingular.TrialChoice.Responses
