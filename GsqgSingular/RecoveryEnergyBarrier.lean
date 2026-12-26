/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyTests

@[expose] public section

/-!
# Recovery with a separate finite family of geometric barriers

The profile part of the barrier is fixed by the PDE and the local models.
The remaining geometric tests may form the empty family. Their improvement
can use the new C⁴ and integrated margins at every earlier time.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C c' C' first k β D m K B : ℝ} {n : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path}
  {hα : 1 < α} {hu : α < 2} {J : Type*} {E : J → ℝ → ℝ}

/-- The only implication involving the auxiliary scores concerns the
additional geometric tests. No improvement of a profile test is an input. -/
def Preparation (hα : 1 < α) (hu : α < 2) (B k m β D : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path)
    (E : J → ℝ → ℝ) : Prop :=
  ModelContinuous α b n W ∧ Initial β m n z W ∧
  (∀ j, ContinuousOn (E j) (Icc 0 (T b))) ∧ (∀ j, E j 0 < 1) ∧
  ∀ S ∈ Ioc 0 (T b), physical hα hu n B z S →
    Bounds hα hu B S D m n z y W → (∀ j, ∀ t ∈ Icc 0 S, E j t ≤ 1) →
    Inputs hα hu B S k m β n z y W ∧
    (Margins hα hu B S D m n z y W → ∀ j, E j S < 1)

theorem prepare_without_extra (hw : ModelContinuous α b n W)
    (hi : Initial β m n z W)
    (hs : ∀ S ∈ Ioc 0 (T b), physical hα hu n B z S →
      Bounds hα hu B S D m n z y W → Inputs hα hu B S k m β n z y W) :
    Preparation hα hu B k m β D n z y W (fun _ : Empty => fun _ => 0) :=
  ⟨hw,hi,fun _ => continuousOn_const,fun _ => zero_lt_one,
    fun S hS hp h _ => ⟨hs S hS hp h, fun _ _ => zero_lt_one⟩⟩

def tests (hα : 1 < α) (hu : α < 2) (B D m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path)
    (E : J → ℝ → ℝ) : Index n ⊕ J → ℝ → ℝ :=
  Sum.elim (score hα hu B D m n z y W) E

theorem Later.barrier (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hC : C'+2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hmass : ∀ i, i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1))
    (hs : Preparation hα hu B k m β D n z y W E) :
    let F := tests hα hu B D m n z y W E
    (∀ j, ContinuousOn (F j) (Icc 0 (T b))) ∧ (∀ j, F j 0 < 1) ∧
    ∀ S ∈ Ioc 0 (T b), physical hα hu n B z S → (∀ j, ∀ t ∈ Icc 0 S, F j t ≤ 1) →
      (∀ j, F j S < 1) ∧ Margins hα hu B S D m n z y W ∧
      (∀ t ∈ Icc 0 S, controlled b first D n (lengths y)
        (strip hα hu.le B (T_pos b) n z) t) ∧
      TrialGap.small (strip hα hu.le B (T_pos b) n z n S)
        (axis y n S) (width b first (lengths y) n S) := by
  intro F
  obtain ⟨hw,hi,hc,h₀,hstep⟩ := hs
  have hin := hi.margins hα hu B hf hb hC hβ hm hD hg
  refine ⟨?_,?_,?_⟩
  · rintro (j|j)
    · exact score_continuous hα hu B D m n z y hw j
    · exact hc j
  · rintro (j|j)
    · exact hin.strict (T_pos b).le le_rfl hf j
    · exact h₀ j
  · intro S hS hphys hprev
    have hbounds := bounds_of_scores (z := z) (y := y) (W := W) (n := n)
      (B := B) (D := D) (m := m) (hα := hα) (hu := hu) hS.2 hf (fun j => hprev (.inl j))
    obtain ⟨hdata,hgeo⟩ := hstep S hS hphys hbounds (fun j => hprev (.inr j))
    obtain ⟨hout,hctrl,hgap⟩ := h.outputs hk hb hp hC hf hf' hβ hm hD hg ha hmass hS.2 hphys hdata
    refine ⟨?_,hout,hctrl,hgap⟩
    rintro (j|j)
    · exact hout.strict hS.2 hS.1.le hf j
    · exact hgeo hout j

theorem Later.recover [Finite J] (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hC : C'+2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hmass : ∀ i, i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1))
    (hΩ : ∀ i, (0 : Point) ∈ (Ω i).plateau)
    (hs : Preparation hα hu B k m β D n z y W E) :
    recovery hα hu b first D (1/2) 3 n B z (lengths y) := by
  have := index_nonempty n
  obtain ⟨hc,hi,himp⟩ := h.barrier hk hb hp hC hf hf' hβ hm hD hg ha hmass hs
  refine recover_by_improvement hα hu hΩ hf y hg (tests hα hu B D m n z y W E) hc hi ?_
  intro S hS hphys hprev
  obtain ⟨hF,_,hctrl,hgap⟩ := himp S hS hphys hprev
  exact ⟨hF,hctrl,hgap⟩

theorem Later.all_margins [Finite J] (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hC : C'+2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hmass : ∀ i, i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1))
    (hs : Preparation hα hu B k m β D n z y W E)
    {S : ℝ} (hS : S ∈ Ioc 0 (T b)) (hphys : physical hα hu n B z S) :
    Margins hα hu B S D m n z y W ∧ ∀ j, ∀ t ∈ Icc 0 S, E j t ≤ 1 := by
  have := index_nonempty n
  obtain ⟨hc,hi,himp⟩ := h.barrier hk hb hp hC hf hf' hβ hm hD hg ha hmass hs
  have hall := prefix_bounds (tests hα hu B D m n z y W E)
    (fun j => (hc j).mono (Icc_subset_Icc_right hS.2)) hi
    (fun t ht hprev => (himp t ⟨ht.1, ht.2.le.trans hS.2⟩
      (physical_le hα hu hphys ht.1 ht.2.le) hprev).1)
  exact ⟨(himp S hS hphys hall).2.1,fun j => hall (.inr j)⟩

end GsqgSingular.RecoveryEnergy
