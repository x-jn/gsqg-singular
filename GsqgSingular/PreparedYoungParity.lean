/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMoment
public import GsqgSingular.LateIterationParity
public import GsqgSingular.LateIterationTracked

@[expose] public section

/-!
# Parameter dependence and signs of the primitive

The iterated cutoffs act on the common extended interval. Their derivative
has opposite sign under simultaneous reflection in the two spatial
coordinates. All statements also hold after lowering the vertical order.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound)
open LateIteration (Parity Tracked Common pad pad_apply pad_sub)

variable {P : Moving} {G : Grid} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {K Δ B c ε : ℝ} {σ : ℂ}

section
variable {u v : P.Paths G K (domain ε) m}

theorem parity_zero (σ : ℂ) : Parity σ (0 : P.Paths G K (domain ε) m) := by
  have hz (j : ℤ) : Horizontal.Capped.coeff (0 : P.Paths G K (domain ε) m) j = 0 := map_zero (atIndex ..)
  have hzero : Horizontal.value 0 (0 : Jet (domain ε) m) = 0 := by
    simpa only [sub_self] using value_sub 0 (0 : Jet (domain ε) m) 0
  constructor
  · intro j t y
    simp [hz,hzero]
  intro j t y
  simp [hz,hzero]

theorem parity_smul (h : Parity σ u) (j : ℕ) : Parity σ ((j:ℂ) • u) := by
  constructor
  · intro n t y
    simp only [coeff_smul,smul_apply,value_smul,Pi.smul_apply,
      smul_eq_mul,h.1,map_mul,map_natCast]
  intro n t y
  simp only [coeff_smul,smul_apply,value_smul,Pi.smul_apply,smul_eq_mul,h.2]
  ring


theorem parity_sum {ι : Type*} {s : Finset ι} {U : ι → P.Paths G K (domain ε) m}
    (h : ∀ j ∈ s, Parity σ (U j)) :
    Parity σ (∑ j ∈ s, U j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact parity_zero _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem parity_project {U : P.Paths G K (domain ε) (m+1)} (hu : Parity σ U) :
    Parity σ (project U) := by
  have he (j : ℤ) (t : P.Time) :
      Horizontal.value 0 (Horizontal.Capped.coeff (project U) j t) = Horizontal.value 0 (Horizontal.Capped.coeff U j t) := by
    rw [project_coeff,Horizontal.value,Horizontal.value,component_eq _ _ (Nat.zero_le _),
      component_eq _ _ (Nat.zero_le _),coord_derivativeCLM]
    rfl
  simp only [Parity,he]
  exact hu

theorem parity_layer (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hu : Parity σ u) (j : ℕ) : Parity σ (layer (P.admissible hK) Δ j u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [layer_succ]
    exact ih.window hK hb

theorem parity_series (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    {p : ℕ} {Z : ℕ → P.Paths G K (domain ε) m}
    (hz : ∀ j ∈ Finset.Icc 2 p, Parity σ (Z j)) :
    Parity σ (series (P.admissible hK) Δ p Z) := by
  unfold series
  exact parity_sum fun j hj => parity_layer hK hb (hz j hj) j


theorem parity_primitive (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hu : Parity σ u) {p : ℕ} {Z : ℕ → P.Paths G K (domain ε) m}
    (hz : ∀ j ∈ Finset.Icc 2 p, Parity σ (Z j)) :
    Parity σ (primitive (P.admissible hK) Δ p u Z) :=
  (hu.window hK hb).add (parity_series hK hb hz)

theorem parity_initial (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hu : Parity (-1) u) (hv : Parity 1 v)
    {p : ℕ} {Z V : ℕ → P.Paths G K (domain ε) m}
    (hz : ∀ j ∈ Finset.Icc 2 p, Parity (-1) (Z j))
    (hw : ∀ j ∈ Finset.Icc 2 p, Parity 1 (V j)) :
    Parity (-1) (initial (P.admissible hK) Δ p u v Z V) := by
  unfold initial derivativePart
  refine (((hu.window hK hb).add (hv.window_dx hK hb)).add
    (parity_series hK hb hz)).add (parity_sum fun j hj => ?_)
  exact parity_smul ((parity_layer hK hb (hw j hj) (j-1)).window_dx hK hb) j

end

section
variable {A : Type*} [TopologicalSpace A] {Q : A → Moving}
    {I : Set ℝ} [CompactSpace I] {u : ∀ z, (Q z).Paths G K E m}

theorem tracked_zero : Tracked I (Q:=Q) (fun z => (0 : (Q z).Paths G K E m)) := by
  have he (z : A) : pad I (0 : (Q z).Paths G K E m) = 0 := by
    simpa only [sub_zero,sub_self] using
      pad_sub I (0 : (Q z).Paths G K E m) (0 : (Q z).Paths G K E m)
  unfold Tracked
  simp only [he]
  exact continuous_const


theorem tracked_smul (hu : Tracked I u) (b : ℂ) :
    Tracked I (Q:=Q) (fun z => b • u z) := by
  have he (z : A) : pad I (b • u z) = b • pad I (u z) := by
    refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [pad_apply,coeff_smul,coeff_smul,smul_apply,
      smul_apply,pad_apply]
  unfold Tracked at *
  simp_rw [he]
  exact (continuous_const : Continuous (fun _ : A => b)).smul hu

theorem tracked_sum {ι : Type*} {s : Finset ι}
    {U : ι → ∀ z, (Q z).Paths G K E m} (h : ∀ j ∈ s, Tracked I (U j)) :
    Tracked I (Q:=Q) (fun z => ∑ j ∈ s, U j z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tracked_zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem tracked_project {U : ∀ z, (Q z).Paths G K E (m+1)}
    (h : Tracked I U) : Tracked I (Q:=Q) (fun z => project (U z)) := by
  have he (z : A) : pad I (project (U z)) = project (pad I (U z)) := by
    refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [pad_apply,project_coeff,project_coeff,pad_apply]
  unfold Tracked at *
  simp_rw [he]
  exact (Capped.diff G 0 (LateIteration.uniform I) E
    (show 0+m+0 ≤ m+1 by omega)).map.continuous.comp h


variable {p : ℕ} {Z V : ℕ → ∀ z, (Q z).Paths G K E m}
    {v : ∀ z, (Q z).Paths G K E m}
    (hK : 0 ≤ K) (hb : ∀ z, CutBound G Δ 0 m K (Q z).base B c)

include hb

theorem tracked_layer (hu : Tracked I u) (j : ℕ) :
    Tracked I (Q:=Q) (fun z => layer ((Q z).admissible hK) Δ j (u z)) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    simp only [layer_succ]
    exact ih.window hK hb

theorem tracked_series (hz : ∀ j ∈ Finset.Icc 2 p, Tracked I (Z j)) :
    Tracked I (Q:=Q) (fun z => series ((Q z).admissible hK) Δ p (fun j => Z j z)) := by
  unfold series
  exact tracked_sum (Q:=Q) (U:=fun j z => layer ((Q z).admissible hK) Δ j (Z j z))
    fun j hj => tracked_layer hK hb (hz j hj) j

theorem tracked_primitive (hu : Tracked I u)
    (hz : ∀ j ∈ Finset.Icc 2 p, Tracked I (Z j)) :
    Tracked I (Q:=Q) (fun z => primitive ((Q z).admissible hK) Δ p (u z) (fun j => Z j z)) :=
  (hu.window hK hb).add (tracked_series hK hb hz)

theorem tracked_initial (hu : Tracked I u) (hv : Tracked I v)
    (hz : ∀ j ∈ Finset.Icc 2 p, Tracked I (Z j))
    (hw : ∀ j ∈ Finset.Icc 2 p, Tracked I (V j)) :
    Tracked I (Q:=Q) (fun z => initial ((Q z).admissible hK) Δ p
      (u z) (v z) (fun j => Z j z) (fun j => V j z)) := by
  unfold initial derivativePart
  refine (((hu.window hK hb).add (hv.window_dx hK hb)).add
    (tracked_series hK hb hz)).add ?_

  refine tracked_sum (Q:=Q) (ι:=ℕ) (s:=Finset.Icc 2 p) (U:=fun (j : ℕ) z => (j:ℂ) • dx ((Q z).admissible hK) Δ
    (layer ((Q z).admissible hK) Δ (j-1) (V j z))) ?_
  intro j hj
  exact tracked_smul ((tracked_layer hK hb (hw j hj) (j-1)).window_dx hK hb) (j:ℂ)

end

end GsqgSingular.PreparedYoung.Packet
