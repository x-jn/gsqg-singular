/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyInput

@[expose] public section

/-!
# Separation from the nonnegative younger scalar

A single separation test on the transported younger sum suffices for
every later passive label. The actual amplitudes are strictly positive.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C first B S : ℝ} {n i j k : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}

theorem dominated_by_younger (hα : 1 < α) (hu : α ≤ 2) (B : ℝ)
    (hf : 0 < first) (z : Trials Ω α b first c C)
    (hk : k < j) (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) (x : Point) :
    Schauder.amplitude z j * strip hα hu B (T_pos b) n z j t x ≤
      TrialYoung.younger hα hu B n z k t x := by
  let a := fun r => Schauder.amplitude z r * strip hα hu B (T_pos b) n z r t x
  have ha (r : ℕ) : 0 ≤ a r :=
    mul_nonneg (RecoveryEnergy.amplitude_pos hf z r).le
      (TrialYoung.strip_range hα hu B n z r ⟨t,ht⟩ x).1
  have he : k+(j-k-1)+1 = j := by omega
  have hmem : j-k-1 ∈ Finset.range (n-k) := Finset.mem_range.mpr (by omega)
  have hh := Finset.single_le_sum (f := fun r => a (k+r+1)) (fun r _ => ha _) hmem
  rw [he] at hh
  exact hh

theorem support_subset_younger (hα : 1 < α) (hu : α ≤ 2) (B : ℝ)
    (hf : 0 < first) (z : Trials Ω α b first c C)
    (hk : k < j) (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    tsupport (strip hα hu B (T_pos b) n z j t) ⊆
      tsupport (TrialYoung.younger hα hu B n z k t) := by
  refine closure_mono ?_
  intro x hx
  have hx' : strip hα hu B (T_pos b) n z j t x ≠ 0 := hx
  have hp := lt_of_le_of_ne (TrialYoung.strip_range hα hu B n z j ⟨t,ht⟩ x).1 hx'.symm
  exact (mul_pos (RecoveryEnergy.amplitude_pos hf z j) hp).trans_le
    (dominated_by_younger hα hu B hf z hk hj ht x) |>.ne'

/-- Shared open subsets of the plateau, normally periodic unions.
The orientation of y'-x is the same one used for the younger source. -/
def Protected (hα : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b)
    (U : ℝ → ℕ → Set Point) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ j ≤ n,
    IsOpen (U s j) ∧ EqOn (strip hα hu.le B (T_pos b) n z j s) (fun _ => 1) (U s j) ∧
    ∀ x ∉ U s j, ∀ y' ∈ tsupport (TrialYoung.younger hα hu.le B n z j s),
      span y first s j / 4 ≤ PV.radius (y'-x)

theorem Protected.separated {P : Division} (h : Protected hα hu B S n z y P.U)
    (hf : 0 < first) (hS : S ≤ T b) (hi : i+1 ≤ n)
    (htime : Divided P.N S P.τ P.ℓ)
    (hwidth : ∀ s ∈ Icc 0 S, ∀ k < i+1, span y first s (i+1) ≤ span y first s k / 4)
    (hG : ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l),
      EqOn (P.G l t) (fun _ => 1) (P.U (t+P.τ l) (i+1)))
    (hdis : ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ k < i+1,
      ∀ x ∈ tsupport (P.G l t), ∀ x' ∉ P.U (t+P.τ l) k,
        span y first (t+P.τ l) k / 10 ≤ PV.radius (x'-x)) :
    P.separated hα hu B S n z y i := by
  refine ⟨hwidth,fun s hs k hk => (h s hs k (hk.le.trans hi)).2.1,
    ?_,fun s hs => (h s hs _ hi).1, ?_, fun s hs => (h s hs _ hi).2.2⟩
  · intro l hl t ht k hk x hx x' hx'
    have hs := htime.mem hl (Ioo_subset_Icc_self ht)
    have ht' := Icc_subset_Icc_right hS hs
    rcases hx with hq|hg
    · have hy := support_subset_younger hα hu.le B hf z hk hi ht' hq
      have hsep := (h _ hs k (hk.le.trans hi)).2.2 x' hx' x hy
      rw [← neg_sub x' x,PV.radius_neg] at hsep
      have hd : 0 < span y first (t+P.τ l) k :=
        width_pos hf (fun j _ => (y j).F.positive _ ht')
      exact le_trans (by linarith : span y first (t+P.τ l) k / 10 ≤
        span y first (t+P.τ l) k / 4) hsep
    · exact hdis l hl t ht k hk x hg x' hx'
  · intro l hl t ht
    have hs := htime.mem hl (Ioo_subset_Icc_self ht)
    exact (h _ hs _ hi).2.1.trans (hG l hl t ht).symm

end GsqgSingular.RecoveryEnergy
