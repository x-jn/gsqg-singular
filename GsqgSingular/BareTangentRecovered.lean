/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentRow
public import GsqgSingular.RecoveryEnergyNesting

@[expose] public section

/-!
# The bare estimate at the recovered scales

The physical frequency and integer wave count determine the first
width. The closed older plateau conditions here are those of recovery.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open TorusFlow Scales LayerScale FrameChain
open Causal.Observed (speed matrix)
open OldFlow (Supports CommonGrowth samples allowance bareRadius)
open OldField (PlateauPrefix rowVelocity)
open PV.Convolution.Growth (Gevrey)
open RecoveryEnergy (span Plateaus)
open FirstScale (waveCount countExponent)
open Band (Bump)

variable {α e b first B c C lo S : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
variable {W : ℕ → Schauder.Window} {z : TrialUpdate.Trials W α b first c C}
    {y : ℕ → Stage b} {ha : 1 < α} {hu : α < 2}

theorem recovered_prefix (hp : Plateaus ha hu B S n z y)
    (hf : 0 < first) (hL : 1 ≤ L b 0)
    (h₀ : 4*first*(L b 0)^6 ≤ 1) (hi : i ≤ n) :
    PlateauPrefix ha hu B n z y i ((L b 0)^6) S := by
  intro t ht j hj x hx hy
  apply hp t ht j (hj.trans hi) x _ hy
  cases j with
  | zero =>
    change |x.1| ≤ (π+1)/first
    change |x.1| ≤ (L b 0)^6 + 1/4 at hx
    rw [le_div_iff₀ hf]
    linarith only [mul_le_mul_of_nonneg_right hx hf.le,h₀,pi_gt_three,
      mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 6)) hf.le]
  | succ _ => exact hx

def observed (ha : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ) : Prop :=
  let F := (y i).F
  let l := L b i
  let U := rowVelocity ha hu B n z y i
  let V := speed ha hu.le B (T_pos b) n z i
  ∃ a₀ : ℝ, Supports (previousStage y i).F (previousWidth b first i) l a₀ S V
      (F.δ (w b i)) (allowance l) ∧
    CommonGrowth (samples U V (rowNarrow first y i)) F.g 0 S (Q b (i+1)^5)

def recoveredEstimate (ha : 1 < α) (hu : α < 2) (φ : ℝ → ℝ) (m : ℕ)
    (B : ℝ) (n : ℕ) (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) : Prop :=
  let F := (y i).F
  let q := Q b (i+1)
  let D := exp (α/100 * √(L b i))
  let r := bareRadius α (L b i) q
  let f := seed φ (w b i) r
  let core := Metric.closedBall (0:Point) (w b i*r)
  let u := wind_regular ha hu B n z y hi h₀ hS
  let a := LayerScale.amplitude α b first (lengths y) (i+1)
  let K := moving F α (w b i) (Causal.Observed.cutoff α b i) a
  let G := profile K u f ⌈q^m⌉₊
  bareEstimate K u a q m f (copies core) G ∧
  (∀ (t : Icc 0 S) (x : Point), |x.1| ≤ 4*D → |x.2| ≤ 1/2 →
    F.pull (w b i) G t x = 1) ∧
  ∀ t : Icc 0 S, 2*span y first t (i+1)*D < 1 ∧ clearance α first y t i (tsupport (G t) ∪
    copies (Metric.closedBall 0 (2*span y first t (i+1)*D)))

theorem eventually_recovered (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) (hm : 1 ≤ m)
    (hc : 0 < c) (hl : 0 < lo) (hi₀ C C' : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ f ∈ Icc lo hi₀,
    let first := f / (waveCount α (L b 0):ℝ)
    ∀ (W : ℕ → Schauder.Window) (z : TrialUpdate.Trials W α b first c C)
      (B : ℝ) (n : ℕ) (y : ℕ → Stage b) {c' S : ℝ},
      Growth b c' C' n (lengths y) →
      (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first (lengths y) j) →
      ∀ (h₀ : 0 < S) (hS : S ≤ T b), Plateaus ha hu B S n z y →
      ∀ i (hi : i ≤ n),
        EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S) →
        observed ha hu B S n z y i →
        recoveredEstimate ha hu φ m B n z y hi h₀ hS := by
  have hα := zero_lt_one.trans ha
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using tendsto_exp_atTop
  filter_upwards [hL.eventually_ge_atTop 2,hL.eventually_ge_atTop (4*hi₀),
    TrialYoung.first_amplitude hα hu hl,
    eventually_row ha hu hφ he hgev hm hc C C' (α*countExponent α + 1)]
    with b h₂ hlarge hamp hrow
  intro f hf first W z B n y c' S hg heq h₀ hS hp i hi hM hobs
  obtain ⟨a₀,hs,hG⟩ := hobs
  have hl' := hl.trans_le hf.1
  have hf₀ : 0 < first := (FirstScale.first_amplitude_pos hα hu h₂ hl').2.1
  have hl₁ : 1 ≤ L b 0 := by linarith only [h₂]
  have hs₀ := (OldFlow.first_period_cost ha hu hl₁ hlarge hl' hf.2 rfl).1
  exact hrow first hf₀ hs₀ (hamp f hf.1) W z B n y hg heq h₀ hS le_rfl i hi
    (recovered_prefix hp hf₀ hl₁ hs₀ hi) (fun _ ht => hM ht) hs hG

end GsqgSingular.BareTangent
