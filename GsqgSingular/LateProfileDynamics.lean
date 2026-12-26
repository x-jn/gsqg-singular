/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTemporalGraph
public import GsqgSingular.LateProfileTemporalSeed
public import GsqgSingular.LateProfileStage

@[expose] public section

/-!
# Uniform derivative estimate for the chosen correction

The constant is independent of the truncation and of the positive
analytic clock. We retain the clock rate when differentiating in
physical time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
open Set Filter MeasureTheory
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.Capped Propagator LateGraph
open LateProfile.Lattice
open StripTimes PacketBudget
open Band (density)
open GraphLevel (Event bands shape)
open GraphLevel.Estimates (Bounded domain)
open LateIteration (Controlled)

variable {α e R c₀ η M H : ℝ} {φ : ℝ → ℝ}
    {J : ℕ → ℝ} {w : StripProfile α e φ} {σ : Band.Scales (α-1) R e}
    [IsProbabilityMeasure (density φ)]

theorem selected_derivative (Z : Program w σ c₀ η J)
    (ha : 1 < α) (hu : α < 2) (hM : 0 < M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {I : Type} [TopologicalSpace I] {W : Z.Cell l}
        {D : I → Motion (nextScale l) (clockPower α)}
        (v : Responses W D) (x : I) (τ : ℝ → ℝ) (f : Column α e (D x) H M)
        (Bhat : C((clockAt (D x)).Time,ℝ))
        (E₀ E₁ : Column α e (D x) H M → Column α e (D x) H M)
        {gain a t : ℝ} {T : Set ℝ} {b : Event → ℝ} {ν : ℝ → ℝ},
        let P := clockAt (D x)
        let N := rounds (mass M l)
        let y := v.run x H M τ f Bhat E₀ E₁
        let Y := y.scheme.run y.row N
        Controlled y.scheme (observation w σ 14) y.row (ballPower α 14) gain →
        Y.Derivatives → UniqueDiffOn ℝ T → ContDiffOn ℝ 1 τ T →
        ContDiffOn ℝ 1 b (shape T (bands e)) →
        HasDerivWithinAt τ (ν t) T t → 0 ≤ ν t →
        ∀ hs : MapsTo τ T (Icc P.a 0), ∀ ht : t ∈ T, τ t ∈ P.J →
          ((D x).stretch α (energyOrder α) (jetOrder α)).lam ⟨τ t,hs ht⟩ = a →
          Bounded (domain e) 13 (ν t * (C*start l))
            (LateProfile.graphDot e T (y.graph b) t a - LateProfile.graphDot e T b t a) ∧
          (∀ {p ρ : ℝ}, LateProfile.Plane.Overlap e T ρ p (y.graph b) b → ρ < p →
            Bounded (domain e) 13 (ν t * (C*start l))
              (LateProfile.graphDot e T (LateProfile.Plane.copy p (y.graph b) b) t a -
                LateProfile.graphDot e T b t a)) := by
  let R₀ := tunedRange w σ
  have hR : 1 ≤ R₀.hi + 1 := le_add_of_nonneg_left (R₀.pos.le.trans R₀.upper)
  let A := clockPower α
  let b := energyOrder α
  let c := jetOrder α
  have h14 : 0 < 14 := by decide
  obtain ⟨B,hB,δ,_,hcut⟩ := motion_cells R₀ ha hu hH hM A b c 14
  obtain ⟨C,hC,hseed⟩ := Instant.seed_price w h14 Z.profile R₀ hB.le Z.nonneg (max 0 (J 15))
  have hrate := Instant.actual (T := Hyperplane.FullGraph (density φ)) Z.rate.1
    (le_refl (ballPower α 14)) hB.le (Motion.price_nonneg φ α 14 Z.C)
    hM.le R₀ w h14 Z.profile b c A
  have hnn := zero_le_one.trans hR
  refine ⟨2^13*(C+1)*(R₀.hi+1)^13,by positivity,?_⟩
  filter_upwards [hcut,hrate] with l hcut' hrate'
  intro I _ W D v x τ f Bhat E₀ E₁ gain a t T bg ν P N y Y hball hd hi hc hb
    hσ hv hs ht hj hFreq
  have hf := v.interval x
  obtain ⟨_,hcell⟩ := hcut' (D x) hf
  have hW := W.on_motion (D x) (v.freq x)
  let hmn : 0+14 ≤ 15 := by decide
  have hh : P.sliceMass P.J y.row.d ≤ C :=
    hseed (D x) b c hf hW.2.2.2.1 hW.1 hW.2.1 hW.2.2.2.2
      (cap_nonneg M l) (hcell 0 (Nat.zero_le _)) ((v.bounds x).1.lower hmn)
      ((VerticalJet.norm_shiftLinear_le _ 15 hmn W.u).trans
        (W.size.trans (le_max_right _ _)))
  let s : P.Time := ⟨τ t,hs ht⟩
  have h₀ : Instant.mass s y.row.d ≤ C * P.r₀ := by
    rw [mul_comm C]
    exact mul_le_mul (LateIteration.allowance_bound P s)
      ((Instant.le_frozen s y.row.d).trans ((freeze_slice (s := s) hj y.row.d).trans hh))
      (LateStart.slice_nonneg _ _) P.rpos.le
  have hsum := hrate' (D x) (observation w σ 14) y.scheme y.row (v.rate_eq x) hf rfl rfl
    (fun u => ((v.solver x).picked h14 Z.profile (cap_nonneg M l) u).graph)
    (fun j hj => hcell (j+1) hj) (fun j hj => (hball j hj.le).2.1) s hj
  have hcost : Instant.mass s Y.d ≤ (C+1)*P.r₀ := by
    rw [add_mul,one_mul]
    exact hsum.trans (add_le_add h₀ le_rfl)
  have hP : P.a < 0 := P.early.trans_lt (neg_lt_zero.mpr P.Spos)
  have he := (hd.evolves (by decide : 13+1 ≤ 14)).2
  have hg := graph_joint hP w.width w.thin h14 hs hc hd.1 he hb
  have hl := (motion_window R₀ (D x) hf α b c (s := τ t) (hs ht) a hFreq).2 hj.1
  have hr : P.r₀ = start l := Carrier.Principal.terminal (D x) b c α
  rw [← hr]
  have hdot := Instant.packet_rate (by decide : 13+1 ≤ 14) w.width w.thin hs hi ht hσ hv hd hb hg
    hcost hR hl
  have hp := P.rpos
  exact ⟨hdot,fun ho hp' => Instant.plane_rate ho hp' ht (by positivity) hdot⟩

end GsqgSingular.TrialChoice.Responses
