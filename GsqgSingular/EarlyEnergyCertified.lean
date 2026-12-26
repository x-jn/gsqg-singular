/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyZero
public import GsqgSingular.EarlyEnergySelected
public import GsqgSingular.EarlyEnergyOrders

@[expose] public section

/-!
# True-kernel residual on an arbitrary observed physical prefix

The early equation and the slow background are solved once, before
choosing a prefix. The projection fixes every coordinate of the old
field whenever the measured data are realized. This gives estimates
at each available spatial order for the same selected solution. The
exterior velocities are extended by zero outside the two bands.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet indices)
open PacketBudget (boxSize)
open StripTimes (nextScale)
open Scales (L H T T_pos)
open FrameChain (Stage lengths)
open TrialUpdate (Domain packetRate)
open RecoveryEnergy (Plateaus Matched)
open Causal.Observed (cutoff matrix)
open TrialYoung (outer movingData)

namespace Stream
variable {s : Stream} {p : Tuning} {l S R : ℝ} {W : Path} {V U : Velocity} {j : ℕ}

theorem EarlyBounds.resultOn (h : s.EarlyBounds p l S W j)
    (hw : s.Regular p l W S) (hR : R ≤ S)
    (hc : ∀ t ∈ Icc 0 R, s.ComparisonAt p l t V U j) :
    s.Result p l R W (zeroExtend V) (zeroExtend U) j := by
  have sub : Icc 0 R ⊆ Icc 0 S := Icc_subset_Icc_right hR
  have hr (t : ℝ) (ht : t ∈ Icc 0 R) :=
    residual_extend s p l W V U (h.margins _ (sub ht))
  refine ⟨⟨fun t ht => h.control.small t (sub ht),
    fun t ht => h.control.uniform t (sub ht),fun t ht => h.control.tail t (sub ht)⟩,
    ⟨fun t ht x => (hw.transport t (sub ht) x).mono sub,?_,?_⟩,
    fun t ht => h.margins t (sub ht),fun t ht => h.support t (sub ht)⟩
  · intro t ht
    rw [hr _ ht]
    exact (h.residual t (sub ht) V U (hc t ht)).1
  intro t ht
  rw [hr _ ht]
  exact (h.residual t (sub ht) V U (hc t ht)).2

theorem Result.sup_error (h : s.Result p l S W V U j) (hS : 0 ≤ S) :
    let E := s.residual p l W V U
    let R := boxSize p.α l
    (⨆ t : Icc 0 S, (localCb j R (E t) + localSobolev j R (E t))) ≤ exp (-250*p.M l) := by
  let : Nonempty (Icc 0 S) := ⟨⟨0,le_rfl,hS⟩⟩
  exact ciSup_le fun t => h.accurate.combined t.property

end Stream

variable {p : Tuning} {α b c C C₀ C' τ lo hi first B S t : ℝ} {i j n m : ℕ}
  {K : ℕ → ℝ} {y : ℕ → Stage b} {W Wb : Path} {g : Field}
  {z : Domain p.α b first c C K}
  {Y : Domain p.α b first c C K → Stage b}
  {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
  {d : FrameData p C lo hi (L b i)}

theorem Faithful.comparison (h : Faithful p.lower p.upper C' B n i Y P)
    (h₀ : d.Prepared (project P z) (movingData p.lower p.upper.le B n i z (Y z)))
    (hj : j ≤ p.m)
    (hy : y i = Y z) (hg : LayerScale.Growth b c C' n (lengths y)) (hz : Matched n z y)
    (hS : S ≤ T b) (hpl : Plateaus p.lower p.upper B S n z y)
    (hM : EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S))
    (ht : t ∈ Icc 0 (min S d.S)) :
    let θ := movingData p.lower p.upper.le B n i z (Y z)
    (d.packet (project P z) θ Wb).ComparisonAt p (L b i) t
      (outer p.lower p.upper B n i (cutoff p.α b i) z (Y z)) (Young.actual p (L b i) θ) j := by
  have ht₁ : t ∈ Icc 0 S := Icc_subset_Icc_right (min_le_left _ _) ht
  have ht₂ : t ∈ Icc 0 d.S := Icc_subset_Icc_right (min_le_right _ _) ht
  let u : Icc 0 (T b) := ⟨t,Icc_subset_Icc_right hS ht₁⟩
  refine h₀.compare hj ht₂ ?_
  rw [show project P z t = P (z,u) from project_at P z u]
  exact h z y hy hg hz hS hpl u ht₁ (hM ht₁) []

theorem Faithful.result (h : Faithful p.lower p.upper C' B n i Y P)
    (h₀ : d.Prepared (project P z) (movingData p.lower p.upper.le B n i z (Y z)))
    (hj : j ≤ p.m)
    (hy : y i = Y z) (hg : LayerScale.Growth b c C' n (lengths y)) (hz : Matched n z y)
    (hS : S ≤ T b) (hpl : Plateaus p.lower p.upper B S n z y)
    (hM : EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S)) :
    let θ := movingData p.lower p.upper.le B n i z (Y z)
    let s := d.packet (project P z) θ Wb
    s.Regular p (L b i) W d.S → s.EarlyBounds p (L b i) d.S W j →
    s.Result p (L b i) (min S d.S) W
      (zeroExtend (outer p.lower p.upper B n i (cutoff p.α b i) z (Y z)))
      (zeroExtend (Young.actual p (L b i) θ)) j := by
  intro θ s hw he
  exact he.resultOn hw (min_le_right _ _) fun _ ht =>
    h.comparison h₀ hj hy hg hz hS hpl hM ht

/-- A single monotone sequence of thresholds upgrades every selected
solution. The constants in the slow and joining estimates can depend
on the spatial order. No new trial, exterior projection or terminal
profile is chosen during the upgrade. -/
theorem certified_tail (a : Parameters) (D V r : ℕ → ℝ)
    (hC₀ : 1 ≤ C₀) (hc : a.c ≤ 16*packetRate a.α c)
    (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ j, r j ≤ u j) ∧
    ∀ {b first C' τ B : ℝ} {K : ℕ → ℝ} {i n m : ℕ}
      {Y : Domain a.α b first c a.H K → Stage b}
      {P : C(Domain a.α b first c a.H K × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
      (_ : Selected a C' τ B n i m Y P)
      (z : Domain a.α b first c a.H K)
      (d : FrameData (a.tune 8) a.H a.lo a.hi (L b i)),
      d.T = T b → ∀ (Wb : Path) (g : Field) (W : Path),
      let θ := youngPath a B n i Y z
      let s := d.packet (project P z) θ Wb
      s.Solution (a.tune 8) (L b i) d.S g W →
      ∀ j, u j ≤ L b i →
      let p := (a.adjust (D j) (V j)).tune j
      s.Slow p (L b i) d.S → Stream.Joining p (L b i) d.S Wb g →
      s.Solution p (L b i) d.S g W ∧
      s.EarlyBounds p (L b i) d.S W j ∧
      (⨆ t : Icc 0 d.S, sobolev j ((W-Wb) t)) ≤ exp (-(a.c/2)*nextScale (L b i)) ∧
      ∀ (y : ℕ → Stage b) {S : ℝ}, y i = Y z → LayerScale.Growth b c C' n (lengths y) →
      Matched n z y → S ≤ T b → Plateaus a.lower a.upper B S n z y →
      EqOn (y i).M (matrix a.lower a.upper.le B (T_pos b) n z i) (Icc 0 S) →
      s.Result p (L b i) (min S d.S) W
        (zeroExtend (outer a.lower a.upper B n i (cutoff a.α b i) z (Y z)))
        (zeroExtend (Young.actual p (L b i) θ)) j := by

  obtain ⟨u,hmono,hr,hu⟩ := order_thresholds (fun j =>
    prepared_upgrade a j (D j) (V j) hC₀ hc hB hV) r
  refine ⟨u,hmono,hr,?_⟩
  intro b first C' τ B K i n m Y P h z d ht Wb g W θ s hw j hj p hs hg
  have hP : ContinuousOn (project P z) (Icc 0 d.S) :=
    (project_slice P z).mono (Icc_subset_Icc_right (d.time.2.trans_eq ht))
  have hθ : PreparedYoung.Source (16*packetRate a.α c) (L b i) d.T (youngPath a B n i Y) := by
    rw [ht]
    exact h.source
  obtain ⟨hpre,hsol,he⟩ := hu j (L b i) hj 8 d (project P z) hP
    (youngPath a B n i Y) hθ z Wb g W hs hg hw
  have hj' : j ≤ p.m :=
    (Nat.le_add_right j 3).trans ((a.adjust (D j) (V j)).reserve j)
  refine ⟨hsol,he,he.control.sup_small d.time.1 hj',?_⟩
  intro y S hy hg' hz hS hpl hM
  exact Faithful.result (p := p) (d := d.reindex j (D j) (V j)) (Wb := Wb)
    h.fixed hpre hj' hy hg' hz hS hpl hM hsol.toRegular he

end GsqgSingular.EarlyEnergy
