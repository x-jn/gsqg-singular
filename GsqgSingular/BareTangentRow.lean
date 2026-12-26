/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangent
public import GsqgSingular.BareTangentNarrow
public import GsqgSingular.BareTangentClearance
public import GsqgSingular.OldFlowExterior

@[expose] public section

/-!
# The physical bare row with its two support margins

The old velocity controls transport with a small allowance of forcing.
Smallness of the actual tail forcing and the tube hypotheses of the
bare estimate are conclusions of the proof.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open TorusFlow Scales LayerScale FrameChain
open Causal.Observed (speed matrix)
open OldFlow (Supports CommonGrowth samples allowance bareRadius)
open OldField (PlateauPrefix rowVelocity)
open PV.Convolution.Growth (Gevrey)
open RecoveryEnergy (span)
open Band (Bump)

variable {α e c : ℝ} {φ : ℝ → ℝ} {m : ℕ}

theorem eventually_row (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) (hm : 1 ≤ m)
    (hc : 0 < c) (C C' floor : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → 4*first*(L b 0)^6 ≤ 1 → L b 0 ^ (-floor) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : TrialUpdate.Trials W α b first c C)
        (B : ℝ) (n : ℕ) (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first (lengths y) j) →
        ∀ (h₀ : 0 < S) (hS : S ≤ T b), (L b 0)^6 ≤ R → ∀ i (hi : i ≤ n),
        PlateauPrefix ha hu B n z y i R S →
        (∀ t ∈ Icc 0 S, (y i).M t = matrix ha hu.le B (T_pos b) n z i t) →
        let F := (y i).F
        let q := Q b (i+1)
        let l := L b i
        let D := exp (α/100 * √l)
        let r := bareRadius α l q
        let f := seed φ (w b i) r
        let core := Metric.closedBall (0:Point) (w b i*r)
        let U := rowVelocity ha hu B n z y i
        let V := speed ha hu.le B (T_pos b) n z i
        let u := wind_regular ha hu B n z y hi h₀ hS
        ∀ {a₀ : ℝ},
          Supports (previousStage y i).F (previousWidth b first i) l a₀ S V
            (F.δ (w b i)) (allowance l) →
          CommonGrowth (samples U V (rowNarrow first y i)) F.g 0 S (q^5) →
          let a := LayerScale.amplitude α b first (lengths y) (i+1)
          let K := moving F α (w b i) (Causal.Observed.cutoff α b i) a
          let G := profile K u f ⌈q^m⌉₊
          bareEstimate K u a q m f (copies core) G ∧
          (∀ (t : Icc 0 S) (x : Point), |x.1| ≤ 4*D → |x.2| ≤ 1/2 →
            F.pull (w b i) G t x = 1) ∧
          ∀ t : Icc 0 S, 2*span y first t (i+1)*D < 1 ∧
            clearance α first y t i (tsupport (G t) ∪
              copies (Metric.closedBall 0 (2*span y first t (i+1)*D))) := by
  filter_upwards [eventually_profile ha hu hφ he hgev hm hc C C' floor 1,
    eventually_narrow α,eventually_clearance ha hu floor C' 1,OldFlow.row_forcing ha hu,
    TrialWidths.eventually_tail (zero_lt_one.trans ha) hc C floor,eventually_gt_atTop 0]
      with b hprofile hn hclear hforce htail hb
  intro first hf hf₁ hfloor W z B n y c' R S hg heq h₀ hS hR i hi hp hM
    F q l D r f core U V u a₀ hs hG a K G
  have hL : 1 ≤ (L b 0)^6 := one_le_pow₀ (one_lt_L hb 0).le
  have hR' := hL.trans hR
  have hf' : first ≤ 1 := by
    linarith only [hf₁,hf,mul_le_mul_of_nonneg_left hL hf.le]
  have hv (t : ℝ) (ht : t ∈ Icc 0 S) :=
    hforce (B := B) hf hg (htail first hfloor W z n) heq i hi t (Icc_subset_Icc_right hS ht)
  obtain ⟨hgeometry,hcore⟩ := hn hf hf₁ y hg le_rfl hR hS i hi u hs hv
  obtain ⟨hbare,hplateau⟩ :=
    hprofile first hf hfloor W z B n y hg heq h₀ hS hR' i hi hp hM
      (rowNarrow first y i) V hG hgeometry hcore
  refine ⟨hbare,hplateau,?_⟩
  intro t
  obtain ⟨hsmall,h₂,h₃⟩ := hclear first hf hf' hfloor n y hg hR' i hi t
    (Icc_subset_Icc_right hS t.property)
  have ht : transported u core t ⊆ OldField.tube first R y 1 i t ∩ Metric.closedBall 0 1 :=
    subset_inter ((hcore t).1.trans (hgeometry t t.property).2) (hcore t).2
  exact ⟨hsmall,(hbare.clearance t ht h₂).union h₃⟩

end GsqgSingular.BareTangent
