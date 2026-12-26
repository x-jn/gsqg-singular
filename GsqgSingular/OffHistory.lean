/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedResult
public import GsqgSingular.OffExtract
public import GsqgSingular.CausalObservedSharp
public import GsqgSingular.ScaleTraceDistribution

@[expose] public section

/-! # Closed punctured regularity on the selected orbit -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Diagonal

open Scales SmoothStability StrictPeak StripLimit Terminal OffCenter
variable {α b P : ℝ} {χ : Path} {v : Velocity} {f z : Field}
  {M : ℝ} {A B : ℝ → ℝ}

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def Envelopes (S : ℝ) (u : Velocity) : Prop :=
  0 < liminf (ScaleTrace.normalizedCurl S u) (𝓝[<] S) ∧
  0 < limsup (ScaleTrace.topCurl S u) (𝓝[<] S) ∧
  0 < liminf (ScaleTrace.lowTail S u) atTop ∧ 0 < limsup (ScaleTrace.tail S u) atTop

def CompleteHistory (α b P : ℝ) (f : Field) (χ : Path) (v : Velocity)
    (z : Field) (M : ℝ) (A B : ℝ → ℝ) : Prop :=
  History α b P f χ v z M A B ∧
    SpatiallySmooth P (closeScalar P χ z) ∧ VectorSmooth P v ∧
    EndMap.Sharp.Strong b P v ∧ Envelopes P v

theorem rescale_smooth {S a : ℝ} (ha : 0 < a) (he : a*P = S)
    (h : SpatiallySmooth S (closeScalar S χ z)) :
    SpatiallySmooth P (closeScalar P (fun t => a • χ (a*t)) (a • z)) := by
  apply (h.scale ha he).congr
  intro t _
  have he' : a*t < S ↔ t < P := by rw [← he,mul_lt_mul_iff_right₀ ha]
  by_cases hlt : t < P <;> simp only [closeScalar,he',hlt,ite_true,ite_false]


def FullResult (α b : ℝ) : Prop :=
  ∃ (f : Field) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
    Outcome α (T b) f χ v z M A B ∧ TerminalFlow b v ∧
    ∀ P : ℝ, 0 < P →
      let a := T b / P
      CompleteHistory α b P (a • f) (fun t => a • χ (a*t)) (zoom a v)
        (a • z) (a*M) (fun β => a*A β) (fun β => a*B β)

theorem FullResult.at_time (h : FullResult α b) (hp : 0 < P) :
    ∃ f χ v z M A B, CompleteHistory α b P f χ v z M A B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := h
  exact ⟨_,_,_,_,_,_,_,hh P hp⟩

theorem Selected.complete (h : Selected α b) (ha : 1 < α) (hu : α < 2) : FullResult α b := by
  obtain ⟨first,c,C,K,x,hstart,C',τ,θ,u,q,y,hb,hf,hc,hC,hC',ht,
    hs,he,hg,hw,hq,hj₄,hj,hcluster,hrec,hradial,hlim,hflow⟩ := h
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hp,_,o,_,hscaled⟩ :=
    (StrictPeak.of_singular ha hu.le hb' hf hstart hlim).prescribe_all ha hu
  have hpre := hrec.prefix_bounds ha hu hb hf hc hC' hs he hg hj₄ hcluster.2.1
  have hjets := hpre.local_estimates ha hu hs he hcluster.1
  obtain ⟨hscalar,hvector⟩ := OffCenter.extract ha hu hs hjets hφ hp o
  have hT := hflow hφ hp o.maximal o.blowup.2.2.1
  have haw := EndMap.away ha hu hb' hf hs he hg hj hcluster.1 hp o.maximal o.blowup.2.2.1
  have henv := EndMap.envelope ha hu (by linarith : 1 ≤ b) hf hc hs he hg hj hcluster hp
    o.maximal o.blowup.2.2.1
  have hcurv := EndMap.curvature ha hu hb' hf hs he hg hj₄ hj hcluster.1 hp o.maximal o.blowup.2.2.1
  have hlow := EndMap.lower ha hu (by linarith : 1 ≤ b) hf hC hc hC' ht hs he hg hw hq hj
    hcluster hφ hp o.maximal o.blowup.2.2.1 henv hcurv o.velocity.2.2.2.2.2.2.1
  have hsharp := EndMap.Sharp.sharp_of_prepared ha hu (by linarith : 1 ≤ b)
    hf hC hc hC' ht hs he hg hw hq hj hcluster hradial hφ hp o henv hcurv
  refine ⟨center p.val,χ,v,z,M,A,B,o,hT,?_⟩
  intro P hP
  obtain ⟨op,hpeak,E,hE⟩ := hscaled P hP
  obtain ⟨hz,hint,hactive⟩ := ScaleTrace.actual_rates ha hu hb hf
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 3) hc hC ht
    hs he hg hw hq hφ hp o.maximal o.blowup.2.2.1 hP
  have hen := ScaleTrace.actual_distribution ha hu hb hf
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 3) hc hC ht
    hs he hg hw hq hφ hp o.maximal o.blowup.2.2.1 hP
  have hpos := div_pos (T_pos b) hP
  have hd : T b / P * P = T b := div_mul_cancel₀ _ hP.ne'
  refine ⟨?_,rescale_smooth hpos hd hscalar,hvector.scale hpos hd,
    hsharp.scale hpos hd,hen.2.2.2⟩
  refine ⟨op,hpeak,⟨E,hE⟩,hE.scalar_bound,rates_of_trace ha hu hb' op hz hint hactive,
    haw.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),
    henv.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),
    hcurv.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),
    hlow.scale (div_pos (T_pos b) hP) (div_mul_cancel₀ _ hP.ne'),hT.rescale hP ?_⟩
  exact fun s hs hsp => TorusFlow.of_solves (hE.solves s ⟨hs,hsp⟩)

end GsqgSingular.Causal.Observed.Diagonal
