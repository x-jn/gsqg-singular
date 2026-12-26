/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedModelsClose
public import GsqgSingular.CausalObservedScaled
public import GsqgSingular.CausalObservedPeakRates
public import GsqgSingular.CausalObservedLower
public import GsqgSingular.StrictPeakScale
public import GsqgSingular.ScaleTracePower

@[expose] public section

/-!
# Joint prescribed history, starting with one subsequential limit

The existential quantifiers for the initial datum, maximal pair and
terminal scalar precede the universal quantifier for the lifespan.
For each requested lifespan the same positive dilation is applied to
all of them. Every limit used in the tangent and rate arguments is
taken along the subsequence from the strict maximum argument.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.Causal.Observed.Diagonal

open Scales SmoothStability StrictPeak StripLimit Terminal
open PeakRates (WeakFailure matrixSecondary)

variable {α b P : ℝ} {χ : Path} {v : Velocity} {f z : Field}
  {M : ℝ} {A B : ℝ → ℝ}

set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

/-- All observables are evaluated on the indicated velocity on its
own physical time interval. -/
def Rates (b P : ℝ) (v : Velocity) : Prop :=
  ScaleTrace.Active b P v ∧
  liminf (ScaleTrace.secondary P v) (𝓝[<] P) = 117/5 ∧
  liminf (matrixSecondary P v) (𝓝[<] P) = 117/5 ∧
  (∀ r : ℝ, 0 < r →
    (IntegrableOn (fun t => |rotation (v t) 0| ^ r) (Ico 0 P) ↔ r < 16/25) ∧
    (IntegrableOn (fun t => ‖fderiv ℝ (v t) 0‖ ^ r) (Ico 0 P) ↔ r < 16/25)) ∧
  ∀ r : ℝ, 16/25 ≤ r →
    WeakFailure P r (fun t => |rotation (v t) 0|) ∧
    WeakFailure P r (fun t => ‖fderiv ℝ (v t) 0‖)

/-- In particular, the maximal pair witnessing the blowup and
the pair used in every trace, energy, uniqueness and orientation
assertion are the same functions. -/
def History (α b P : ℝ) (f : Field) (χ : Path) (v : Velocity)
    (z : Field) (M : ℝ) (A B : ℝ → ℝ) : Prop :=
  Outcome α P f χ v z M A B ∧ TorusPeak P χ ∧
  (∃ E, Witness α P f χ v E M) ∧
  BddAbove ((fun t => mean (fun x => χ t x ^ 2)) '' Ico 0 P) ∧
  Rates b P v ∧ EndMap.Away P v ∧ EndMap.Envelope b P v ∧ EndMap.Curvature P v ∧
  EndMap.Lower b P v ∧ TangentAt b P v

theorem History.witness (h : History α b P f χ v z M A B) : WitnessAt α P := by
  obtain ⟨_,_,⟨_,hw⟩,_⟩ := h
  exact hw.forget

theorem History.tangent (h : History α b P f χ v z M A B) : AtTime α b P := by
  obtain ⟨o,_,_,_,_,_,_,_,_,ht⟩ := h
  exact ⟨f,χ,v,M,o.blowup,o.even,o.maximal,o.diverges,o.toPrescribed.velocity,ht⟩

theorem History.closed_peak (h : History α b P f χ v z M A B) {t : ℝ} (ht : t ∈ Icc 0 P) :
    Peak (closeScalar P χ z t) ∧
    (∀ y, closeScalar P χ z t y = closeScalar P χ z t 0 ↔ y ∈ range lattice) ∧
    ∀ y : Quotient.Torus, y ≠ 0 →
      Quotient.descend (closeScalar P χ z t) y < Quotient.descend (closeScalar P χ z t) 0 :=
  h.1.closed_peak t ht

theorem rates_of_trace (ha : 1 < α) (hu : α < 2) (hb : 0 < b)
    (o : Outcome α P f χ v z M A B)
    (hz : liminf (ScaleTrace.secondary P v) (𝓝[<] P) = 117/5)
    (hint : ∀ r : ℝ, 0 < r →
      (IntegrableOn (fun t => |rotation (v t) 0| ^ r) (Ico 0 P) ↔ r < 16/25))
    (hw : ScaleTrace.Active b P v) : Rates b P v := by
  have hp := o.blowup.2.1
  have hs (s : ℝ) (hs : 0 < s) (hsp : s < P) : Solves α f s χ v :=
    o.maximal.solves s hs (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hsp).trans_eq o.blowup.2.2.1.symm)
  obtain ⟨C,hC,h⟩ := PeakRates.compare ha hu hs (fun t ht => (o.flat t ht).1)
  have hg := fun t ht => (h t ht).2
  refine ⟨hw,hz,PeakRates.secondary hp hC hg o.physical hz,?_,?_⟩
  · intro r hr
    exact ⟨hint r hr,(PeakRates.integrability hs hC hg hr).trans (hint r hr)⟩
  intro r hr
  have h' : WeakFailure P r (fun t => |rotation (v t) 0|) := by
    intro B
    obtain ⟨y,hy,hB⟩ := hw.weak_failure hb hp hr B
    exact ⟨y,zero_lt_one.trans_le hy,hB⟩
  exact ⟨h',PeakRates.weak_failure h'⟩

/-- A single unscaled trajectory works for all prescribed lifespans. -/
def Result (α b : ℝ) : Prop :=
  ∃ (f : Field) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
    Outcome α (T b) f χ v z M A B ∧ TerminalFlow b v ∧
    ∀ P : ℝ, 0 < P →
      let a := T b / P
      History α b P (a • f) (fun t => a • χ (a*t)) (zoom a v)
        (a • z) (a*M) (fun β => a*A β) (fun β => a*B β)

theorem Result.at_time (h : Result α b) (hp : 0 < P) :
    ∃ f χ v z M A B, History α b P f χ v z M A B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := h
  exact ⟨_,_,_,_,_,_,_,hh P hp⟩

theorem Result.witness (h : Result α b) (hp : 0 < P) : WitnessAt α P := by
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := h.at_time hp
  exact hh.witness

theorem Result.exponent (h : Result α b) : AtExponent α := by
  obtain ⟨f,hf⟩ := (h.witness zero_lt_one).blowup
  exact ⟨f,1,hf⟩

theorem Selected.result (h : Selected α b) (ha : 1 < α) (hu : α < 2) : Result α b := by
  obtain ⟨first,c,C,K,x,hstart,C',τ,θ,u,q,y,hb,hf,hc,hC,hC',ht,
    hs,he,hg,hw,hq,hj₄,hj,hcluster,_,_,hlim,hflow⟩ := h
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hp,_,o,_,hscaled⟩ :=
    (StrictPeak.of_singular ha hu.le hb' hf hstart hlim).prescribe_all ha hu
  have hT := hflow hφ hp o.maximal o.blowup.2.2.1
  have haw := EndMap.away ha hu hb' hf hs he hg hj hcluster.1 hp o.maximal o.blowup.2.2.1
  have henv := EndMap.envelope ha hu (by linarith : 1 ≤ b) hf hc hs he hg hj hcluster hp
    o.maximal o.blowup.2.2.1
  have hcurv := EndMap.curvature ha hu hb' hf hs he hg hj₄ hj hcluster.1 hp o.maximal o.blowup.2.2.1
  have hlow := EndMap.lower ha hu (by linarith : 1 ≤ b) hf hC hc hC' ht hs he hg hw hq hj
    hcluster hφ hp o.maximal o.blowup.2.2.1 henv hcurv o.velocity.2.2.2.2.2.2.1
  refine ⟨center p.val,χ,v,z,M,A,B,o,hT,?_⟩
  intro P hP
  obtain ⟨op,hpeak,E,hE⟩ := hscaled P hP
  obtain ⟨hz,hint,hactive⟩ := ScaleTrace.actual_rates ha hu hb hf
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 3) hc hC ht
    hs he hg hw hq hφ hp o.maximal o.blowup.2.2.1 hP
  refine ⟨op,hpeak,⟨E,hE⟩,hE.scalar_bound,rates_of_trace ha hu hb' op hz hint hactive,
    haw.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),
    henv.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),
    hcurv.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),
    hlow.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),hT.rescale hP ?_⟩
  exact fun s hs hsp => TorusFlow.of_solves (hE.solves s ⟨hs,hsp⟩)

end GsqgSingular.Causal.Observed.Diagonal
