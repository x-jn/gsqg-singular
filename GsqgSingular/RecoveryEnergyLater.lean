/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyInput

@[expose] public section

/-!
# Moving-strip recovery on a physical prefix

The threshold K is selected before fixing the scales and the final index.
The true passive profile is used on every piece, including both traces.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open GlobalEnergy UniformDecay

variable {α : ℝ}

def Later (hα : 1 < α) (hu : α < 2) (K : ℝ) : Prop :=
  ∀ {b first c C c' C' k β m B S D : ℝ} {n i : ℕ} {Ω : ℕ → Window}
    {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : Path} {P : Division},
    K ≤ k → 40 ≤ b → prefactor α Cut.shape k ≤ b → C'+2 ≤ b →
    0 < first → first ≤ 1 → 0 ≤ β → β+5 ≤ m → β+3 ≤ D →
    Growth b c' C' n (lengths y) → Matched n z y →
    i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1) →
    S ≤ T b → physical hα hu n B z S → Comparison hα hu B S k m β n z y i W P →
    ∀ s ∈ Icc 0 S, Improved α b D m i (span y first s (i+1))
      (TrialUpdate.axis y (i+1) s) (strip hα hu.le B (T_pos b) n z (i+1) s) (W s)

set_option maxHeartbeats 1600000 in
theorem later (hα : 1 < α) (hu : α < 2) : ∃ K > 0, Later hα hu K := by
  obtain ⟨K,hK,hen⟩ := GlobalEnergy.divided_layer_h6 hα hu
  refine ⟨K,hK,?_⟩
  intro b first c C c' C' k β m B S D n i Ω z y W P hk hb hp hC hf hf' hβ hm hD
    hg ha hi hmass hS hphys hcomp
  obtain ⟨hreg,hsep,heq,hbnd,hglue,hW,hzero,hstretch⟩ := hcomp
  obtain ⟨htime,hG,hmatch,hr,hrc⟩ := hreg
  obtain ⟨hsmall,hflat,hdist,hopen,hagree,hyoung⟩ := hsep
  obtain ⟨hSup,hinit,hres⟩ := hbnd
  let j := i+1
  let q := strip hα hu.le B (T_pos b) n z
  let g := (Schauder.profile z j).val
  let d := span y first
  let L₁ := lengthAt α first y i
  let O := turn y j
  let Q₁ := TorusFlow.passive (TorusFlow.of_solves hphys.2) g
  let A := fun s l => TorusFlow.passive (TorusFlow.of_solves hphys.2) (labels n j z l) s
  let δ := fun l t => d (t+P.τ l) j
  have hM : 2 ≤ m := by linarith
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hS
  have he : EqOn Q₁ (q j) (Icc 0 S) := (real_strip hphys hS j).symm
  have hδ (s : ℝ) (hs : s ∈ Icc 0 S) (l : ℕ) (hl : l ≤ j) : 0 < d s l :=
    hg.width hf (hl.trans hi) (hsub hs)
  have h₁ (s : ℝ) (hs : s ∈ Icc 0 S) : d s j ≤ 1 := by
    refine (hsmall s hs 0 (Nat.succ_pos _)).trans ?_
    change first / 4 ≤ 1
    linarith
  have hcont (l : ℕ) (hl : l < P.N+1) : ContinuousOn (δ l) (Icc 0 (P.ℓ l)) :=
    delta_continuous (i := i) (first := first) (y := y) hS htime hl
  have hpos (l : ℕ) (hl : l < P.N+1) (t : ℝ) (ht : t ∈ Icc 0 (P.ℓ l)) : 0 < δ l t :=
    hδ _ (htime.mem hl ht) _ le_rfl
  have hbudget (l : ℕ) (hl : l < P.N+1) (t : ℝ) (ht : t ∈ Icc 0 (P.ℓ l)) :
      (δ l t)⁻¹ ≤ Real.exp (Q b j ^ m) :=
    RecoveryEnergy.width_cost hb hC hM hg (Nat.le_of_succ_le hi) (hsub (htime.mem hl ht))
  have hη (s : ℝ) (hs : s ∈ Icc 0 S) (l : ℕ) (hl : l ≤ j) :
      factor α (Schauder.amplitude z l) (d s l) ≤ 4 * H b l :=
    factor_bound hα hu hf hg ha (hl.trans hi) (hsub hs)
  have hplat (s : ℝ) (hs : s ∈ Icc 0 S) (l : ℕ) (hl : l < j) :
      EqOn (A s l) (fun _ => Schauder.amplitude z l) (P.U s l) := by
    unfold A
    rw [older_passive hphys hS hl hs]
    intro x hx
    rw [Pi.smul_apply, smul_eq_mul, hflat s hs l hl hx, mul_one]
  have hys (s : ℝ) (hs : s ∈ Icc 0 S) (x : Point) (hx : x ∉ P.U s j) :
      ∀ x' ∈ tsupport (A s j), d s j / 4 ≤ PV.radius (x'-x) := by
    unfold A
    rw [younger_passive hphys hS j hs]
    exact hyoung s hs x hx
  have hq (l : ℕ) (hl : l < P.N+1) (t : ℝ) (ht : t ∈ Ioo 0 (P.ℓ l)) :
      shifted (P.τ l) Q₁ t = q j (t+P.τ l) :=
    he (htime.mem hl (Ioo_subset_Icc_self ht))
  have hsep' (l : ℕ) (hl : l < P.N+1) (t : ℝ) (ht : t ∈ Ioo 0 (P.ℓ l)) (a : ℕ) (hl' : a < j) :
      ∀ x ∈ tsupport (shifted (P.τ l) Q₁ t) ∪ tsupport (P.G l t),
        ∀ y' ∉ P.U (t+P.τ l) a, d (t+P.τ l) a / 10 ≤ PV.radius (y'-x) := by
    rw [hq l hl t ht]
    exact hdist l hl t ht a hl'
  have hwet (l : ℕ) (hl : l < P.N+1) (t : ℝ) (ht : t ∈ Ioo 0 (P.ℓ l)) :
      EqOn (shifted (P.τ l) Q₁ t) (P.G l t) (P.U (t+P.τ l) j) := by
    rw [hq l hl t ht]
    exact hagree l hl t ht
  have hmodel (l : ℕ) (hl : l < P.N+1) (t : ℝ) (ht : t ∈ Ioo 0 (P.ℓ l)) (x : Point) :
      let s := t+P.τ l
      let K := PV.Convolution.squareVelocity α (L₁ s) (O s)
      let a := Schauder.amplitude z j
      time (P.ℓ l) (P.G l) t x + fderiv ℝ (P.G l t) x
        ((Clock.physicalVelocity hα hu.le B (datum n z) s -
          a • K (shifted (P.τ l) Q₁ t) + a • K (P.G l t)) x) = P.r l t x := by
    rw [hq l hl t ht]
    exact heq l hl t ht x
  have hinit' : SupBound (δ 0 0) 6 (g-P.G 0 0) (Real.exp (-80 * Q b j ^ m)) := by
    have hwidth : δ 0 0 = w b i := by
      change width b first (lengths y) (i+1) (0+P.τ 0) = _
      rw [zero_add,htime.1,hg.initial_width (Nat.le_of_succ_le hi)]
    rw [hwidth]
    exact hinit
  have hall := hen (b := b) (c := k) (β := β) (m := m) (z := 0)
    (j := j) (N := P.N) (F := labels n j z) (a := Schauder.amplitude z)
    (τ := P.τ) (ℓ := P.ℓ) (g := g) (G := P.G) (r := P.r) (d := d)
    (L := L₁) (O := O) (U := P.U) hphys.2 (Schauder.profile z j).regular
    (fun l _ => labels_regular n j z l) (labels_sum hi z)
    (RecoveryEnergy.amplitude_pos hf z j).le hk hb hp hβ hm hS htime.1 htime.2.2.1
    htime.2.2.2 hG hmatch hcont (fun _ hl _ ht => hδ _ (htime.mem hl ht))
    (fun _ hl _ ht => h₁ _ (htime.mem hl ht)) hbudget hr
    (fun l hl => residual_integrable (hrc l hl) (hr l hl) (hcont l hl) (hpos l hl))
    (fun s hs => cutLength_pos (hδ s hs j le_rfl) α b i)
    (fun _ hs => transpose_radius (axis_unit y j (hsub hs))) hsmall hη
    (fun _ ha => older_bound hf z ha) (younger_bound hf hmass) hplat hsep' hopen hwet
    hys hSup hmodel
    (fun _ hl _ ht => delta_speed hS htime hl ht
      (hstretch _ (htime.mem hl (Ioo_subset_Icc_self ht)))) hinit' hres
  intro s hs
  obtain ⟨l,hl,t,ht,rfl⟩ := htime.cover hs
  have herr : size (δ l t) (Q₁ (t+P.τ l) - P.G l t) ≤ Real.exp (-20 * Q b j ^ m) ∧
      (∀ v : Word, v.length ≤ 4 → ∀ x, |GlobalEnergy.jet (δ l t) v (Q₁ (t+P.τ l)) x|
        < Q b j ^ (β+3) / 2) := hall l hl t ht
  rw [he hs] at herr
  have hqr : SmoothPeriodic (q j (t+P.τ l)) :=
    strip_regular hα hu.le B (T_pos b) n z j (hsub hs)
  have hgr : FinReg 6 (P.G l t) := ((hG l hl).1 t ht).mono (by decide)
  have hunit := axis_unit y j (hsub hs)
  refine ⟨jet_margin hqr (hpos l hl t ht) hD herr.2, ?_, ?_⟩
  · intro v hv x hx
    exact glued_error hqr hgr (hW _ hs) (hpos l hl t ht) (h₁ _ hs) (large_budget hb hM j)
      herr.1 (frame_radius hunit) hv (hglue l hl t ht v hv x hx)
  · exact gap_glued hα hu hb hM i hqr hgr (hW _ hs) (hpos l hl t ht) (h₁ _ hs)
      hunit herr.1 (fun x hx => hglue l hl t ht [] (by decide) x
        (test_square_subset hα hu b i hx)) (hzero _ hs)

end GsqgSingular.RecoveryEnergy
