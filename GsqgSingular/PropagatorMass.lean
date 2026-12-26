module

public import GsqgSingular.PropagatorSup
public import GsqgSingular.PropagatorVertical

@[expose] public section

/-! # The weighted graph path norm with arbitrary frequency measure

Both suprema are taken before the frequency integral. The sum over
vertical orders is also outside the time supremum. This is the exact
ordering of ev:norm, including for the discontinuous moving weights.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal.VerticalJet Set MeasureTheory

variable {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u a L P C D S U : ℝ} {ρ v : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    {ν : Measure ℝ} {X : ℝ → C(Icc u 0,Jet E M)}
    (ι : Jet E M →L[ℝ] H)

def graphEnergy (ρ v : ℝ → ℝ) (k : ℝ) (f : C(Icc u 0,Jet E M)) :=
  pathSup u ρ v (vFactor M) (fun x => ‖ι x‖) k f

def graphJets (ρ : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (k : ℝ) (f : C(Icc u 0,Jet E M)) (j : ℕ) :=
  pathSup u ρ (w j) (fun z => horizontal M z j) (fun x => ‖component E M j x‖) k f

def graphIntegrand (L : ℝ) (ρ v : ℝ → ℝ) (w : ℕ → ℝ → ℝ)
    (k : ℝ) (f : C(Icc u 0,Jet E M)) :=
  energyDiscount L k * graphEnergy ι ρ v k f +
    ∑ j ∈ Finset.range (M+1), graphJets ρ w k f j

theorem graphEnergy_eq {f : ℝ → Jet E M} (hf : ContinuousOn f (Icc u 0))
    (ρ v : ℝ → ℝ) (k : ℝ) :
    graphEnergy ι ρ v k ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩ =
      vSup u ρ v M |k| (fun t => ι (f t)) :=
  pathSup_eq hf ρ v (vFactor M) (fun x => ‖ι x‖) k

theorem graphJets_eq {f : ℝ → Jet E M} (hf : ContinuousOn (extendLeft a f) (Icc u 0))
    (ρ : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (k : ℝ) (j : ℕ) :
    graphJets (u := u) ρ w k
      ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩ j =
      verticalSup u a ρ w |k| f j :=
  pathSup_eq hf ρ (w j) (fun z => horizontal M z j)
    (fun x => ‖component E M j x‖) k

theorem measurable_energyDiscount (L : ℝ) : Measurable (energyDiscount L) := by
  have h : MeasurableSet {k : ℝ | abs (|k|-1) ≤ 1/L^40} :=
    measurableSet_le ((continuous_abs.sub continuous_const).abs.measurable) measurable_const
  exact Measurable.ite h measurable_const measurable_const

theorem measurable_graphIntegrand (L : ℝ) (hu : u ≤ 0) (hρ : ContinuousOn ρ (Icc u 0))
    (hv : MonotoneOn v (Icc u 0)) (hv₀ : 0 < v u)
    (hw : ∀ j ≤ M, MonotoneOn (w j) (Icc u 0)) (hw₀ : ∀ j ≤ M, 0 < w j u)
    (hX : AEStronglyMeasurable X ν) :
    AEStronglyMeasurable (fun k => graphIntegrand ι L ρ v w k (X k)) ν := by
  have hj (j : ℕ) (h : j ∈ Finset.range (M+1)) :
      AEStronglyMeasurable (fun k => graphJets ρ w k (X k) j) ν := by
    have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
    exact measurable_pathSup (g := fun z => horizontal M z j) hu (hw j hi) (hw₀ j hi) hρ
      (by unfold horizontal; fun_prop) (component E M j).continuous.norm hX
  have he : AEStronglyMeasurable (fun k => graphEnergy ι ρ v k (X k)) ν :=
    measurable_pathSup (g := vFactor M) hu hv hv₀ hρ (by unfold vFactor; fun_prop) ι.continuous.norm hX
  exact (((measurable_energyDiscount L).aestronglyMeasurable).mul he).add
    (Finset.aestronglyMeasurable_fun_sum _ hj)

variable {g i₀ : ℝ → ℝ} {N : ℝ → ℕ → ℝ}

theorem allowance_integrable (C D U P : ℝ)
    (hg : Integrable (fun k => energyRate L k * g k) ν) (hi : Integrable i₀ ν)
    (hN : ∀ j ≤ M, Integrable (fun k => N k j) ν) :
    Integrable (fun k => linearAllowance M L P C D U k (g k) (i₀ k) (N k)) ν := by
  have hn := integrable_finsetSum (Finset.range (M+1)) (f := fun i k => N k i)
    (fun i h => hN i (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)))
  have hc := ((hg.const_mul (3*C)).add (hn.const_mul (2*C*U*P/L^37))).add
    (hi.const_mul ((3 + 2 * ((M:ℝ)+1)) * D))
  simpa only [linearAllowance,Pi.add_def,← mul_assoc] using hc

/-- Ev:linn as an estimate on actual graph-valued paths. The linear
estimates can be provided almost everywhere. Measurability and
integrability of the output integrand are both conclusions. -/
theorem graph_ev_linn (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hP : 0 ≤ P) (hp : P ≤ L^20)
    (hS : S ≤ U * L^41) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : u ≤ 0) (hρ : ContinuousOn ρ (Icc u 0))
    (hv : MonotoneOn v (Icc u 0)) (hv₀ : 0 < v u)
    (hw : ∀ j ≤ M, MonotoneOn (w j) (Icc u 0)) (hw₀ : ∀ j ≤ M, 0 < w j u)
    (hX : AEStronglyMeasurable X ν)
    (hg : Integrable (fun k => energyRate L k * g k) ν) (hi : Integrable i₀ ν)
    (hN : ∀ j ≤ M, Integrable (fun k => N k j) ν)
    (h : ∀ᵐ k ∂ν, LinearEstimates M L P S C D k (g k) (i₀ k)
      (graphEnergy ι ρ v k (X k)) (N k) (graphJets ρ w k (X k))) :
    Integrable (fun k => graphIntegrand ι L ρ v w k (X k)) ν ∧
      (∫ k, graphIntegrand ι L ρ v w k (X k) ∂ν) ≤
        ∫ k, linearAllowance M L P C D U k (g k) (i₀ k) (N k) ∂ν :=
  ev_linn (v := fun k => graphEnergy ι ρ v k (X k))
    (f := fun k => graphJets ρ w k (X k)) hL hM hP hp hS hC hD h
    (measurable_graphIntegrand ι L hu hρ hv hv₀ hw hw₀ hX)
    (allowance_integrable C D U P hg hi hN)

end GsqgSingular.Propagator
