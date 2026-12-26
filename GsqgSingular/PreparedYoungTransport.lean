/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMoment
public import GsqgSingular.PreparedYoungTime
public import GsqgSingular.LateGraphInverse

@[expose] public section

/-!
# The two derivative identities for the initial primitive

The frequency-zero part of each primitive remains in the time
derivative. The horizontal product rule follows in coefficient space
and therefore holds before any spatial evaluation.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound)
open WeightedStep (extend extend_on)

variable {P : Moving} {G : Grid} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {K Δ B c : ℝ}
    {U X D : P.Paths G K E m}

def Spatial (U X : P.Paths G K E m) : Prop :=
  ∀ i, LateGraph.symbol (G.freq i) • Horizontal.Capped.coeff U i = Horizontal.Capped.coeff X i

def Temporal (U D : P.Paths G K E m) : Prop :=
  ∀ i, P.TimeDeriv (Horizontal.Capped.coeff U i) (Horizontal.Capped.coeff D i)

theorem Spatial.add {U' X' : P.Paths G K E m}
    (hu : Spatial U X) (hv : Spatial U' X') : Spatial (U+U') (X+X') := by
  intro i
  rw [coeff_add,coeff_add,← hu i,← hv i]
  refine ContinuousMap.ext fun t => ?_
  exact smul_add (LateGraph.symbol (G.freq i)) (Horizontal.Capped.coeff U i t)
    (Horizontal.Capped.coeff U' i t)

theorem Temporal.add {U' D' : P.Paths G K E m}
    (hu : Temporal U D) (hv : Temporal U' D') : Temporal (U+U') (D+D') := by
  intro i
  rw [coeff_add,coeff_add]
  exact time_add (hu i) (hv i)

theorem coeff_zero (i : ℤ) : Horizontal.Capped.coeff (0 : P.Paths G K E m) i = 0 :=
  map_zero (atIndex ..)


theorem Spatial.sum {ι : Type*} {s : Finset ι} {u v : ι → P.Paths G K E m}
    (h : ∀ j ∈ s, Spatial (u j) (v j)) :
    Spatial (∑ j ∈ s, u j) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro i
    rw [coeff_zero]
    refine ContinuousMap.ext fun t => ?_
    change LateGraph.symbol (G.freq i) • (0 : Jet E m) = 0
    exact smul_zero _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Temporal.sum {ι : Type*} {s : Finset ι} {u v : ι → P.Paths G K E m}
    (h : ∀ j ∈ s, Temporal (u j) (v j)) :
    Temporal (∑ j ∈ s, u j) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro i
    rw [coeff_zero,time_iff]
    intro t
    rw [map_zero,zero_apply,zero_apply,sub_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Spatial.projected {U X : P.Paths G K E (m+1)}
    (h : Spatial U X) : Spatial (project U) (project X) := by
  intro i
  refine ContinuousMap.ext fun t => ?_
  rw [smul_apply,project_coeff,project_coeff,← h i,
    smul_apply,map_smul]


theorem Temporal.projected {U D : P.Paths G K E (m+1)}
    (h : Temporal U D) : Temporal (project U) (project D) := by
  intro i t ht
  let L := (derivativeCLM E (m+1) (show 0+m ≤ m+1 by omega)).restrictScalars ℝ
  have he (u : P.Paths G K E (m+1)) {s : ℝ} (hs : s ∈ Icc P.a 0) :
      extend (Horizontal.Capped.coeff (project u) i) s = L (extend (Horizontal.Capped.coeff u i) s) := by
    rw [extend_on _ hs,extend_on _ hs,project_coeff]
    rfl
  rw [he D ht]
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t (h i t ht)).congr_of_mem (fun _ hs => he U hs) ht

theorem Spatial.localized (h : Spatial U X) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) :
    Spatial (win (P.admissible hK) Δ U)
      (win (P.admissible hK) Δ X + dx (P.admissible hK) Δ U) :=
  Moving.localDx_coeff hK hb U X h

theorem Temporal.localized (h : Temporal U D) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) :
    Temporal (win (P.admissible hK) Δ U) (win (P.admissible hK) Δ D) :=
  time_window hK hb h

theorem Spatial.power (h : Spatial U X) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) (j : ℕ) :
    Spatial (layer (P.admissible hK) Δ j U) (differentiated (P.admissible hK) Δ j X U) := by
  induction j with
  | zero => simpa only [layer_zero,differentiated,Nat.cast_zero,zero_smul,add_zero] using h
  | succ j ih =>
    rw [layer_succ,← advance _ hb]
    exact ih.localized hK hb


theorem Temporal.power (h : Temporal U D) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) (j : ℕ) :
    Temporal (layer (P.admissible hK) Δ j U) (layer (P.admissible hK) Δ j D) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [layer_succ,layer_succ]
    exact ih.localized hK hb

theorem Spatial.carrier (h : Spatial U X) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) {p : ℕ} {Z V : ℕ → P.Paths G K E m}
    (hz : ∀ j ∈ Finset.Icc 2 p, Spatial (V j) (Z j)) :
    Spatial (primitive (P.admissible hK) Δ p U V)
      (initial (P.admissible hK) Δ p X U Z V) := by
  rw [primitive,initial_eq,series]
  exact (h.localized hK hb).add (Spatial.sum fun j hj => (hz j hj).power hK hb j)

theorem Temporal.carrier (h : Temporal U D) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) {p : ℕ} {V W : ℕ → P.Paths G K E m}
    (hv : ∀ j ∈ Finset.Icc 2 p, Temporal (V j) (W j)) :
    Temporal (primitive (P.admissible hK) Δ p U V)
      (predicted (P.admissible hK) Δ p D W) := by
  simp only [primitive,predicted,series]
  exact (h.localized hK hb).add (Temporal.sum fun j hj => (hv j hj).power hK hb j)

end GsqgSingular.PreparedYoung.Packet
