/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceWind
public import GsqgSingular.TrialChoiceBare
public import GsqgSingular.TrialChoiceEnd
public import GsqgSingular.TrialDivisionPrefix
public import GsqgSingular.BareTangentComparison

@[expose] public section

/-! # A stopped physical comparison from the two local material estimates -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open BareGlue (Track frameRadius JetBound PlaneBound)
open BareTangent (prepared recoveredEstimate barePath)
open RecoveryEnergy (Comparison span Plateaus Nested)
open LayerScale (Growth)
open FiniteHistory (physical)

variable {i l : ℕ} {a S k β rad e : ℝ} {φ : ℝ → ℝ} {U V E P L' q : Path}

def finiteField (α b β : ℝ) (i : ℕ) (U : Path) (t : ℝ) (f : Field) : Prop :=
  BareGlue.Confined (frameRadius α b i) (f - U t) ∧
    ContDiff ℝ (8:ℕ) (f - U t) ∧ PlaneBound 8 (f - U t) (Q b (i+1)^β)

theorem finiteField.across
    (he : ∀ t ∈ Icc 0 a, V t = E t)
    (hl : ∀ t ∈ Icc 0 (T b-a), V (t+a) = L' t)
    (hE : ∀ t ∈ Icc 0 a, finiteField α b β i U t (E t))
    (hL : ∀ t ∈ Icc 0 (T b-a), finiteField α b β i U (t+a) (L' t)) :
    ∀ t ∈ Icc 0 (T b), finiteField α b β i U t (V t) := by
  intro t ht
  rcases le_total t a with h|h
  · rw [he t ⟨ht.1,h⟩]
    exact hE _ ⟨ht.1,h⟩
  have h' : t-a ∈ Icc 0 (T b-a) := ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩
  simpa only [← hl _ h',sub_add_cancel] using hL _ h'
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-- Use the tested path on every closed piece. The rate in the
local estimates is the one prescribed by the chosen single stage. -/
theorem stopped {R : Path} (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hl : laws d α b c C τ c₀) (hf : 0 < first) (hf' : first ≤ 1)
    (hb : 40 ≤ b) (hm : 2 ≤ l) (hk : 2*C ≤ k)
    (hβ : 493 ≤ β) (hβ' : β ≤ Q b (i+1))
    (hJ : ∀ j ≤ 9, uniformBound J j ≤ b)
    (hr : ∀ j, Q b (j+1) + 1/4 ≤ GlobalEnergy.testRadius α b j)
    (hcost : EarlyKernel.cost α ≤ Real.exp (Q b (i+1)^l))
    (ho : Projected ha hu B n s r M A l τ c₀ d H J o)
    (hx : agrees n o x) (hw : Row ha hu B n s r M A l d H J o x g W)
    (hi : i < n) (hS : S ∈ Ioc 0 (T b)) (hphys : physical ha hu n B x S)
    (ha₀ : 0 ≤ a) (hE : Track a 6 E P) (hL : Track (T b-a) 6 L' q)
    (hearly : ∀ t ∈ Icc 0 a, W i t = E t)
    (hlate : ∀ t ∈ Icc 0 (T b-a), W i (t+a) = L' t)
    (hU : Track (T b) 6 U R) (hU₀ : U 0 = fun z => Band.b φ z.2)
    (hU₁ : ∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 1/2 → U t z = 1)
    (hF : ∀ t ∈ Icc 0 (T b), finiteField α b β i U t (W i t))
    (gE : ∀ t ∈ Icc 0 a, t ≤ S → packet ha hu B n x ((o i).y x) i l t (E t) (P t))
    (gL : ∀ t ∈ Icc 0 (T b-a), t+a ≤ S →
      packet ha hu B n x ((o i).y x) i l (t+a) (L' t) (q t))
    (gU : ∀ t ∈ Icc 0 S, slow ha hu B n x ((o i).y x) i l t (U t) (R t)) :
    let y := fun j => (o j).y x
    recoveredEstimate ha hu φ l B n x y hi.le hS.1 hS.2 →
    Observation ha hu B S rad n x y → Plateaus ha hu B S n x y → Nested ha hu B S n x y →
    (∀ t ∈ Icc 0 S, ∀ j < i+1, span y first t (i+1) ≤ span y first t j / 4) →
    (∀ t ∈ Icc 0 S, JetBound (3*frameRadius α b i) 7
      ((barePath ha hu φ l B n x y hi.le hS.1 hS.2 t ∘ (y i).F.A (w b i) t) - U t)
      (Real.exp (-400 * Q b (i+1)^l))) →
    BareGlue.separatedYoung α b i S (y i).F (TrialYoung.younger ha hu.le B n x (i+1))
      (prepared ha hu B n x (y i) i) β →
    ∃ D, Comparison ha hu B S k l (β+1) n x y i (W i) D := by
  intro y hbare hobs hpl hn hwidth hjets hy
  obtain ⟨N,σ,ℓ,_,hd,hd'⟩ :=
    TrialDivision.for_prefix (Γ := packet ha hu B n x ((o i).y x) i l) ha₀ hS.1 hS.2 hE hL hearly hlate gE gL
  obtain ⟨htrack,hg⟩ :=
    TrialDivision.whole (Γ := slow ha hu B n x ((o i).y x) i l) hU hS.1 hS.2 gU
  have h0 := hw.pasted hp he (by linarith) (by omega) hJ hi hU₀
    (hF 0 (left_mem_Icc.mpr (T_pos _).le)).1
  have hbnd := hw.bounds i hi
  refine ⟨_,hbare.comparison hphys hf hf' hb hr hi (ho.growth_at hl x)
    (RecoveryEnergy.matched_of_agrees hx) hwidth hpl hn (hobs.2 i hi.le).1 hd hm hβ hβ'
    (fun t ht => (hF t (Icc_subset_Icc_right hS.2 ht)).1)
    (fun t ht => (hF t (Icc_subset_Icc_right hS.2 ht)).2)
    ?_ hjets hy hcost (fun j hj => (hd' j hj).1) htrack ?_ ?_ h0 ?_
    (stretch_bound ((ho.2.1 i hi.le).2 x) hS.2 hk)⟩
  · intro t ht z _ hz
    have ht' := Icc_subset_Icc_right hS.2 ht
    exact ⟨hU₁ t ht' z hz,hbnd.core t ht' z (by linarith)⟩
  · intro j hj t ht
    exact packet.matched hf hx hi (Icc_subset_Icc_right hS.2 (hd.mem hj ht)) ((hd' j hj).2 t ht)
  · intro t ht
    exact slow.matched hf hx hi (Icc_subset_Icc_right hS.2 ht) (hg t ht)
  · exact fun _ ht => hbnd.test (Icc_subset_Icc_right hS.2 ht)

end GsqgSingular.TrialChoice
