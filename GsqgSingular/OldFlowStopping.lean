/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAbsent
public import GsqgSingular.OldFlowModels
public import GsqgSingular.Prescribe

@[expose] public section

/-!
# Uniform early stopping or genuine blowup

Under smooth survival of the candidate class, one positive distance to
the horizon works for every sufficiently long construction. The index
and the gap are independent of the model choices, of the trial, and
of the cutoff used to parametrize its history.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter FrameChain Scales FiniteHistory
open TrialUpdate (Domain Entry agrees)
open TrialInitial (OutputBound)
open TrialChoice (Projected Row spectral charts Seeds Selects)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C τ c₀ m A e D κ U β M B S Λ R f : ℝ}
    {d : WaveBounds} {φ : ℝ → ℝ} {K H J : ℕ → ℝ} {n : ℕ}
    {ha : 1 < α} {hu : α < 2}

def Failure (α b first c C : ℝ) (K : ℕ → ℝ) : Prop :=
  ∃ q ∈ candidates α b first c C K, ∃ t ∈ Ioc 0 (T b),
    Function.Even (center q.val) ∧ BlowupAt α t (center q.val) ∧
    ∀ P > 0, BlowupAt α P ((t/P) • center q.val)

theorem failure (ha : 1 < α) (hu : α < 2) (h : ¬ Survives α b first c C K) :
    Failure α b first c C K := by
  obtain ⟨q,hq,t,ht,hb,he⟩ := failure_of_not_survives ha hu h
  refine ⟨q,hq,t,⟨hb.2.1,ht⟩,?_,hb,fun _ hp => hb.rescale hp⟩
  intro z
  change q.val (-z) - mean q.val = q.val z - mean q.val
  rw [he z]

def Early (ha : 1 < α) (hu : α < 2) (B S τ β m V : ℝ) (N n : ℕ)
    (x : Domain α b first c C K) (y : ℕ → Stage b) (W : ℕ → Path) : Prop :=
  S ∈ Ioo 0 (T b - gap b τ N) ∧ Quiet b τ V S N n y ∧
    ∃ i < n, Obstruction ha hu B S (β+3) m n x y W i

theorem Survives.early (h : Survives α b first c C K) (ha : 1 < α) (hu : α < 2)
    (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) (ht : 0 < τ) :
    ∃ V > 0, ∃ N : ℕ, 0 < N ∧ 0 < gap b τ N ∧ ∀ {B S Λ β m c₀ R : ℝ} {n : ℕ}
      {x : Domain α b first c C K} {y : ℕ → Stage b} {f : ℕ → ℝ} {W : ℕ → Path},
      N ≤ n → (∀ i ≤ n, (y i).admissible c C τ i) →
      PathWindow ha hu B S Λ β m c₀ R n x y f W → Early ha hu B S τ β m V N n x y W := by
  obtain ⟨V,hV,N,hN,hh⟩ := h.quiet ha hu hb hf hc τ
  refine ⟨V,hV,N,hN,gap_pos b ht N,?_⟩
  intro B S Λ β m c₀ R n x y f W hn hy hw
  have hS : S ∈ Ioc 0 (T b) := by
    obtain ⟨hS,_⟩ := hw.1
    exact hS
  have ho := (hw.2.2.2 S (right_mem_Ioc.mpr hS.1)).1
  have hq := hh ⟨hS.1.le,hS.2⟩ hy ho
  have he := hq.2 N le_rfl hn
  exact ⟨⟨hS.1,he⟩,hq,hw.2.1.resolve_left (he.trans (sub_lt_self _ (gap_pos b ht N))).ne⟩

/-- The alternatives refer to a compact class chosen before the truncation.
All agreeing trials, not only one selected witness, obey the second alternative. -/
def Forced {s : Domain α b first c C K → ℝ → Path → Prop}
    {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
    (ha : 1 < α) (hu : α < 2) (B Λ M A τ β m c₀ R V : ℝ) (N n : ℕ)
    (d : WaveBounds) (H J : ℕ → ℝ) (o : ℕ → Entry (Domain α b first c C K) b) : Prop :=
  (∃ x, agrees n o x) ∧ ∀ x, agrees n o x →
    let y := fun i => (o i).y x
    let f := fun i => ((o i).wave x).f
    ∃ g W S, Row ha hu B n s r M A m d H J o x g W ∧
      PathWindow ha hu B S Λ β m c₀ R n x y f W ∧
      Early ha hu B S τ β m V N n x y W

set_option maxHeartbeats 2000000 in
theorem forced_or_failure (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hβ : 1 ≤ β) (hm : β+5 ≤ m) (he : 0 < e) (he' : e ≤ 1/10)
    (hp : Band.Bump e φ) (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (R : ℝ) :
    ∃ Λ > 0, ∀ J : ℕ → ℝ, ∀ᶠ b : ℝ in atTop,
    ∀ {first : ℝ} {K : ℕ → ℝ}, laws d α b c C τ c₀ →
      0 < first → first ≤ 1 → (∀ i, 1 ≤ K i) →
      Failure α b first c C K ∨ Survives α b first c C K ∧
      ∃ V > 0, ∃ N : ℕ, 0 < N ∧ 0 < gap b τ N ∧
        ∀ n ≥ N, ∀ B > clockCap α b first c C (budget d c₀ C) (β+3) n,
        ∀ {M : ℝ} {H : ℕ → ℝ}
          {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
          (o : ℕ → Entry (Domain α b first c C K) b),
          let s := spectral (b:=b) (first:=first) (c:=c) (C:=C) (K:=K) ha hu B e D κ φ n
          let p := charts e U κ c₀ φ r
          M ≤ 2*A → Projected ha hu B n s p M A m τ c₀ d H J o →
          Forced (s:=s) (r:=p) ha hu B Λ M A τ β m c₀ R V N n d H J o := by
  obtain ⟨Λ,hΛ,h⟩ := projected_window ha hu hd hc hc' hC hA ht ht' h₀ h₀'
    hβ hm he he' hp hκ hD hU R
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [h J,eventually_gt_atTop (0:ℝ)] with b hh hb
  intro first K hl hf hf' hK
  by_cases hs : Survives α b first c C K
  · obtain ⟨V,hV,N,hN,hgap,hwin⟩ := hs.early ha hu hb hf hc ht
    refine Or.inr ⟨hs,V,hV,N,hN,hgap,?_⟩
    intro n hn B hB M H r o s p hM ho
    obtain ⟨hex,hall⟩ := hh B o hl hf hf' hK hM hB ho
    refine ⟨hex,?_⟩
    intro x hx y f
    obtain ⟨g,W,S,hrow,hw⟩ := hall x hx
    exact ⟨g,W,S,hrow,hw,hwin hn (fun i hi => (ho.2.1 i hi).2 x) hw⟩
  exact Or.inl (failure ha hu hs)

end GsqgSingular.OldFlow
end
