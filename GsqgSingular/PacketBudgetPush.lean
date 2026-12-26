/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMask
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

/-!
# Grouping vertical jet series by their output frequency

The total-order norm is taken at the actual output frequency. Both
the horizontal scale and the vertical domains may vary with time.
A single summable majorant controls the sum of the individual time
suprema and permits regrouping at every point of synthesis.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Filter
open scoped Topology

variable {I T : Type*} {E : Set ℝ} [CompactSpace E] {m a : ℕ}
    {G : Grid} {K ρ ω : ℝ} {M : I → ℝ}

theorem A_finite (hω : 0 ≤ ω) (k : ℝ) (X : I → Jet E m) (s : Finset I) :
    A ω k (∑ i ∈ s, X i) ≤ ∑ i ∈ s, A ω k (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (A_add hω k _ _).trans (add_le_add le_rfl ih)

theorem A_series (hω : 0 ≤ ω) (k : ℝ) {X : I → Jet E m}
    (hx : Summable fun i => A ω k (X i)) :
    A ω k (∑' i, X i) ≤ ∑' i, A ω k (X i) := by
  have hs : Summable X := .of_norm_bounded hx (fun i => norm_le_A hω k _)
  have hu : Tendsto (fun s : Finset I => ∑ i ∈ s, X i) atTop (𝓝 (∑' i, X i)) :=
    hs.hasSum
  have ht : Tendsto (fun s : Finset I => A ω k (∑ i ∈ s, X i)) atTop
      (𝓝 (A ω k (∑' i, X i))) := by
    unfold A
    refine tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (((coord E m j).continuous.tendsto _).comp hu).norm
  exact le_of_tendsto_of_tendsto' ht hx.hasSum (A_finite hω k X)

def pushValue {V : Type*} [NormedAddCommGroup V] (pitch : I → ℤ) (X : I → V) (n : ℤ) :=
  ∑' i : pitch ⁻¹' ({n} : Set ℤ), X i

theorem push_series {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] [NormedSpace ℂ V]
    (G : Grid) (pitch : I → ℤ) {X : I → V}
    (hs : Summable (fun i => ‖X i‖)) (x : ℝ) :
    let U := fun i => GraphKernel.phase (G.freq (pitch i)*x) • X i
    Summable U ∧
    HasSum (fun n => GraphKernel.phase (G.freq n*x) • pushValue pitch X n) (∑' i, U i) := by
  intro U
  have h : Summable U := .of_norm_bounded hs fun i => by
    simp only [U,norm_smul,GraphKernel.norm_phase,one_mul,le_refl]
  refine ⟨h,(h.hasSum.tsum_fiberwise pitch).congr_fun fun n => ?_⟩
  have hv : Summable (fun i : pitch ⁻¹' ({n} : Set ℤ) => X i) := hs.of_norm.subtype _
  unfold pushValue
  rw [← hv.tsum_const_smul]
  exact tsum_congr fun i => by unfold U; rw [show pitch i = n from i.property]

theorem push_cost (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω)
    (pitch : I → ℤ) (hM : Summable M) {X : I → Jet E m}
    (hX : ∀ i, gridWeight G a K ρ (pitch i) * A ω (G.freq (pitch i)) (X i) ≤ M i) :
    Summable (fun i => ‖X i‖) ∧
    ∀ n, gridWeight G a K ρ n * A ω (G.freq n) (pushValue pitch X n) ≤
      pushValue pitch M n := by
  have h₀ (i) : A ω (G.freq (pitch i)) (X i) ≤ M i :=
    (le_mul_of_one_le_left (A_nonneg hω _ _) (gridWeight_one G a hK hρ _)).trans (hX i)
  have hs := Summable.of_nonneg_of_le (fun _ => A_nonneg hω _ _) h₀ hM
  refine ⟨Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => norm_le_A hω _ _) hs,?_⟩
  intro n
  let Xn := fun i : pitch ⁻¹' ({n} : Set ℤ) => X i
  have hx : Summable (fun i => A ω (G.freq n) (Xn i)) := by
    refine (hs.subtype _).congr fun i => ?_
    change A ω (G.freq (pitch i)) (X i) = _
    rw [show pitch i = n from i.property]
  have hw := (gridWeight_pos G a K ρ n).le
  refine (mul_le_mul_of_nonneg_left (A_series hω _ hx) hw).trans ?_
  rw [← tsum_mul_left]
  refine (hx.mul_left _).tsum_le_tsum (fun i => ?_) (hM.subtype _)
  have h := hX i
  rw [show pitch i = n from i.property] at h
  exact h

section Time
variable [Nonempty T] {D : T → Set ℝ} [∀ t, CompactSpace (D t)]
    {w : T → ℝ} {X : (t : T) → I → Jet (D t) m}

def jetPeak (G : Grid) (a : ℕ) (K ρ : ℝ) (w : T → ℝ) (pitch : I → ℤ)
    (X : (t : T) → I → Jet (D t) m) (n : ℤ) :=
  gridWeight G a K ρ n * ⨆ t, A (w t) (G.freq n) (pushValue pitch (X t) n)

theorem push_peak (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hw : ∀ t, 0 ≤ w t)
    (pitch : I → ℤ) (hM : Summable M)
    (hX : ∀ t i, gridWeight G a K ρ (pitch i) *
      A (w t) (G.freq (pitch i)) (X t i) ≤ M i) :
    (∀ t, Summable fun i => ‖X t i‖) ∧
    (∀ n, BddAbove (Set.range fun t => A (w t) (G.freq n) (pushValue pitch (X t) n))) ∧
    Summable (jetPeak G a K ρ w pitch X) ∧
    ∑' n, jetPeak G a K ρ w pitch X n ≤ ∑' i, M i := by
  have h (t) := push_cost hK hρ (hw t) pitch hM (hX t)
  have hu (n : ℤ) (t : T) : A (w t) (G.freq n) (pushValue pitch (X t) n) ≤
      pushValue pitch M n / gridWeight G a K ρ n :=
    (le_div_iff₀ (gridWeight_pos _ _ _ _ _)).mpr ((mul_comm _ _).trans_le ((h t).2 n))
  have hdd (n) : BddAbove (Set.range fun t => A (w t) (G.freq n) (pushValue pitch (X t) n)) :=
    ⟨pushValue pitch M n / gridWeight G a K ρ n, by
      rintro _ ⟨t,rfl⟩
      exact hu n t⟩
  have h₀ (n) : 0 ≤ jetPeak G a K ρ w pitch X n := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact mul_nonneg (gridWeight_pos _ _ _ _ _).le
      ((A_nonneg (hw t) _ _).trans (le_ciSup (hdd n) t))
  have h₁ (n) : jetPeak G a K ρ w pitch X n ≤ pushValue pitch M n :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (gridWeight_pos _ _ _ _ _)).mp (ciSup_le (hu n)))
  have h₂ : HasSum (pushValue pitch M) (∑' i, M i) := hM.hasSum.tsum_fiberwise pitch
  have hs := Summable.of_nonneg_of_le h₀ h₁ h₂.summable
  exact ⟨fun t => (h t).1,hdd,hs,(hs.tsum_le_tsum h₁ h₂.summable).trans_eq h₂.tsum_eq⟩

end Time

end GsqgSingular.PacketBudget
