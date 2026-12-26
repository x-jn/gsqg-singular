/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldPaths
public import GsqgSingular.PreparedOldPolynomial
public import GsqgSingular.PreparedOldRealized
public import GsqgSingular.PreparedYoungStage

@[expose] public section

/-!
# The two preparations use the same moving grid and the same clock

The pair below contains the physical old path and both preparations
on the left-extended inverse clock. Its time change is obtained from
the actual frame. One projection serves all final frequencies in the
given interval, including values at an endpoint.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open GsqgSingular.Scales FrameChain
open TrialYoung (outer movingData)
open TrialUpdate (Trials packetRate)
open StripTimes (q exponent)
open ClockContinuity (lam oldTime)
open PreparedYoung (spanBox rate)
open PacketBudget Causal.Exterior

variable {α C₀ Cₘ c C τ lo hi : ℝ} {X : Type} [TopologicalSpace X]

theorem same_grid (C l : ℝ) : grid C l = PreparedYoung.packetGrid C l := rfl

def Paired (α C₀ f Cₘ c C τ b : ℝ) (m i : ℕ) (y : X → Stage b)
    (a : X → Path) (P : C(X × Causal.Time (T b), Input α C₀ (L b i))) : Prop :=
  let l := L b i
  let F := fun x => (y x).F
  let v := fun x => (y x).ref
  let u := T b - τ*l^40/H b i
  let J := q l * H b i
  Paths Cₘ C m (fun x t => P (x,t)) (fun x t => lam f F x t) ∧
  ∃ (t : X → ℝ) (σ : X → spanBox l → Icc 0 (T b)),
    (∀ x, t x ∈ Ioo u (T b) ∧ lam f F x (t x) = q l ^ exponent α ∧
      ∀ s ∈ Icc u (T b), lam f F x s = q l ^ exponent α → s = t x) ∧
    ClockContinuity.Coefficients α J f (q l) F v t ∧
    (∀ x s, (σ x s : ℝ) = oldTime α J F t x s) ∧
    Continuous (Function.uncurry σ) ∧
    PreparedYoung.FullEstimate α J f Cₘ C l m (16*packetRate α c) F t a ∧
    Paths Cₘ C m (fun x s => P (x,σ x s)) (rate α J f l F t)

theorem paired (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hCₘ : 0 < Cₘ) (hC₀ : 1 ≤ C₀) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
    (∀ z, (y z).admissible c C τ i) →
    ∀ (P : C(Trials W α b first c C × Causal.Time (T b), Input α C₀ (L b i))),
    ∀ f ∈ Icc lo hi, Paired α C₀ f Cₘ c C τ b m i y
      (fun z => movingData ha hu.le B n i z (y z)) P := by
  filter_upwards [PreparedYoung.trial_preparation ha hu hc hC ht ht' hlo hhi Cₘ m,
    eventually_all_L (paths ha hu (zero_le_one.trans hC) hCₘ hC₀ hlo m)]
    with b hyoung hold first hf W B n i y hy had P f hfm
  obtain ⟨_,_,hj⟩ := hyoung first hf W B n i y hy had
  obtain ⟨hjoined,hbounds⟩ := hj f hfm
  obtain ⟨t,hx,hw,he,σ,hs,hσ,hL,_,_⟩ := hjoined
  let _ : Nonempty (Causal.Time (T b)) := ⟨⟨0,le_rfl,(T_pos b).le⟩⟩
  let _ : Nonempty (spanBox (L b i)) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  refine ⟨hold i _ _ P.continuous hw.physical.frequency
    (fun x u => hbounds x u u.property),t,σ,hx,hw,hs,hσ,he,?_⟩
  refine hold i _ _ (P.continuous.comp (continuous_fst.prodMk hσ)) hL ?_
  intro x s
  have hf' := hbounds x (σ x s) (σ x s).property
  rw [hs] at hf'
  exact hf'

theorem paired_trial (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hCₘ : 0 < Cₘ) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
    (∀ z, (y z).admissible c C τ i) →
    let l := L b i
    let F := fun v : Trials W α b first c C × Causal.Time (T b) =>
      outer ha hu B n i (radius α 20 l) v.1 (y v.1) v.2
    ∃ P : C(Trials W α b first c C × Causal.Time (T b), Input α C₀ l),
      (∀ v u, sqError (boxSize α l) (coord (P v) []) (coord (P u) []) ≤
        sqError (boxSize α l) (F v) (F u)) ∧
      (∀ v, OldField.Realized α (StripTimes.width α l) (radius α 20 l) (boxSize α l) (F v) →
        ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*C+1)*l) →
        ∀ j ≤ m, ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
          ‖iteratedFDeriv ℝ j (speed Cₘ C lam (P v)) z - iteratedFDeriv ℝ j (F v) z‖ ≤
            exp (-50000*mass Cₘ l)) ∧
      ∀ f ∈ Icc lo hi, Paired α C₀ f Cₘ c C τ b m i y
        (fun z => movingData ha hu.le B n i z (y z)) P := by
  obtain ⟨C₀,hC₀,hP⟩ := trial_preparation ha hu (zero_le_one.trans hC) hCₘ hlo m
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [eventually_all_L hP,paired ha hu hc hC ht ht' hlo hhi hCₘ hC₀ m]
    with b htrial hp first hf W B n i y hy had l F
  obtain ⟨P,h₁,h₂,_⟩ := htrial i hf hc W B n i y hy
  exact ⟨P,h₁,h₂,hp first hf W B n i y hy had P⟩

end GsqgSingular.PreparedOld
