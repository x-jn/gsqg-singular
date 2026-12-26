/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyJoined

@[expose] public section

/-!
# Selection before the physical prefix is known

All widths, trial domains, stages, and frequencies are chosen after
the common threshold in the first scale. The selected map P is kept
fixed for the slow profile, the late graph and the early equation.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy
open Scales (L H T T_pos)
open FrameChain (Stage lengths)
open TrialUpdate (Domain packetRate)
open TrialYoung (movingData)
open SmoothStability FiniteHistory

variable {c C₀ C' τ b first B : ℝ} {n i m : ℕ} {K : ℕ → ℝ}

def youngPath (a : Parameters) (B : ℝ) (n i : ℕ)
    (Y : Domain a.α b first c a.H K → Stage b) (x : Domain a.α b first c a.H K) :=
  movingData a.lower a.upper.le B n i x (Y x)

structure Available (a : Parameters) (τ B : ℝ) (n i m : ℕ)
    (Y : Domain a.α b first c a.H K → Stage b)
    (P : C(Domain a.α b first c a.H K × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))) :
    Prop where
  source : PreparedYoung.Source (16*packetRate a.α c) (L b i) (T b) (youngPath a B n i Y)
  both : ∀ f ∈ Icc a.lo a.hi, PreparedOld.Paired a.α C₀ f a.C c a.H τ b m i Y
    (youngPath a B n i Y) P
  whole : ∀ d : FrameData (a.tune 8) a.H a.lo a.hi (L b i), d.T = T b →
    ∀ z, d.Whole (project P z) (youngPath a B n i Y z)
  traces : ∀ r : Family (a.tune 8) a.H a.lo a.hi (L b i) (T b) (H b i)
                  (Domain a.α b first c a.H K),
    ∀ (Wb : Domain a.α b first c a.H K → Path) (g : Domain a.α b first c a.H K → Field),
      r.Normalized Wb → Continuous (fun z : Domain a.α b first c a.H K × Point => g z.1 z.2) →
      (∀ x, ((r.frame x).packet (project P x) (youngPath a B n i Y x) (Wb x)).Slow
        (a.tune 8) (L b i) (r.S x)) →
      (∀ x, Stream.Joining (a.tune 8) (L b i) (r.S x) (Wb x) (g x)) →
      ∃ W : Domain a.α b first c a.H K → Path, r.Normalized W ∧ ∀ x,
        let d := r.frame x
        let s := d.packet (project P x) (youngPath a B n i Y x) (Wb x)
        d.Prepared (project P x) (youngPath a B n i Y x) ∧
        s.Solution (a.tune 8) (L b i) (r.S x) (g x) (W x) ∧
        s.EarlyBounds (a.tune 8) (L b i) (r.S x) (W x) 8

structure Selected (a : Parameters) (C' τ B : ℝ) (n i m : ℕ)
    (Y : Domain a.α b first c a.H K → Stage b)
    (P : C(Domain a.α b first c a.H K × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))) :
    Prop extends Available a τ B n i m Y P where
  fixed : Faithful a.lower a.upper C' B n i Y P
  observed : OnTrial a.lower a.upper a.C C' B n i m Y P

theorem project_slice {X : Type*} [TopologicalSpace X] {α l : ℝ}
    (P : C(X × Icc 0 (T b), PreparedOld.Input α C₀ l)) (x : X) :
    ContinuousOn (project P x) (Icc 0 (T b)) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((project_cont P).comp ((continuous_const (y := x)).prodMk continuous_id))

theorem select_all (a : Parameters) (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hdecay : a.c ≤ 16*packetRate a.α c) (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V)
    (C' price : ℝ) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop,
    ∀ first : ℝ, 0 < first → first ≤ 1 → L b 0 ^ (-price) ≤ first ^ a.α →
    ∀ (K : ℕ → ℝ) (B : ℝ) (n i : ℕ),
    ∀ Y : Domain a.α b first c a.H K → Stage b, FrameChain.Family Y →
    (∀ z, (Y z).admissible c a.H τ i) →
    ∃ P : C(Domain a.α b first c a.H K × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i)),
      Available a τ B n i m Y P ∧ (i ≤ n → Selected a C' τ B n i m Y P) := by
  obtain ⟨C₀,hC₀,hsel⟩ := choose_projection a.lower a.upper hc a.strain ht ht'
    a.positive a.window (zero_lt_one.trans_le a.mass) C' price m
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hsel,Scales.eventually_all_L
    (FrameData.whole (p := a.tune 8) (hi := a.hi) a.strain a.positive hC₀ hdecay hB hV),
    Scales.eventually_all_L (assignment a 8 hC₀ hdecay hB hV)]
    with b hp hw ha first hf hf' hprice K B n i Y hY had
  obtain ⟨P,hfix,ho,hs,hpair⟩ := hp first hf hf' hprice (TrialUpdate.box b first K)
    B n i Y hY had
  have data : Available a τ B n i m Y P := by
    refine ⟨hs,hpair,?_,?_⟩
    · intro d he z
      exact hw i d (project P z) (by rw [he]; exact project_slice P z)
        (youngPath a B n i Y) (by rw [he]; exact hs) z
    intro r Wb g hb hg hslow hj
    let : TopologicalSpace.PseudoMetrizableSpace Smooth :=
      observe_embedding.toIsInducing.pseudoMetrizableSpace
    exact ha i r (project P) (project_cont P) (youngPath a B n i Y) hs Wb g hb hg hslow hj
  exact ⟨P,data,fun hi => ⟨data,hfix hi,ho hi⟩⟩

theorem select (a : Parameters) (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hdecay : a.c ≤ 16*packetRate a.α c) (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V)
    (C' price : ℝ) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop,
    ∀ first : ℝ, 0 < first → first ≤ 1 → L b 0 ^ (-price) ≤ first ^ a.α →
    ∀ (K : ℕ → ℝ) (B : ℝ) (n i : ℕ), i ≤ n →
    ∀ Y : Domain a.α b first c a.H K → Stage b, FrameChain.Family Y →
    (∀ z, (Y z).admissible c a.H τ i) →
    ∃ P : C(Domain a.α b first c a.H K × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i)),
      Selected a C' τ B n i m Y P := by
  obtain ⟨C₀,hC₀,h⟩ := select_all a hc ht ht' hdecay hB hV C' price m
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [h] with b hb first hf hf' hp K B n i hi Y hY had
  obtain ⟨P,_,hs⟩ := hb first hf hf' hp K B n i Y hY had
  exact ⟨P,hs hi⟩

end GsqgSingular.EarlyEnergy
