/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentDuhamelBound
public import GsqgSingular.BareTangentFamilies

@[expose] public section

/-!
# The retarded coefficients

The scalar ν is signed. In the physical transport problem its value
is −a/δ^α. Every coefficient is defined by well-founded recursion on
its index, using the same externally prescribed velocity and mask.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow

structure Parameters where
  α : ℝ
  δ : ℝ → ℝ
  r : ℝ → ℝ
  ν : ℝ → ℝ
  O : ℝ → Point →L[ℝ] Point

/-- Elementary parameter restrictions for continuous moving cutoffs. -/
def Parameters.Valid (K : Parameters) (T : ℝ) : Prop :=
  1 < K.α ∧ K.α < 2 ∧
  (∀ t ∈ Icc 0 T, 0 < K.δ t) ∧ ContinuousOn K.δ (Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, 0 < K.r t) ∧ ContinuousOn K.r (Icc 0 T) ∧
  ContinuousOn K.ν (Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, ∀ z, PV.radius (K.O t z) = PV.radius z) ∧ ContinuousOn K.O (Icc 0 T)

def row (K : Parameters) (F : ℕ → Path) (i : ℕ) : Path :=
  fun s => diagonal K.α (K.δ s) (K.r s) (K.ν s) (K.O s) (fun j => F j s) i

def remainder (K : Parameters) (F : ℕ → Path) (n : ℕ) : Path :=
  fun s => discarded K.α (K.δ s) (K.r s) (K.ν s) (K.O s) (fun j => F j s) n

variable {T : ℝ} {U : Velocity} {K : Parameters} {i n : ℕ} {f : Field}

def terms (K : Parameters) (h : Regular T U) (f : Field) : ℕ → Path
  | 0 => pull h (start h) f
  | i+1 => duhamel h (row K (fun j => if _ : j ≤ i then terms K h f j else 0) i)
termination_by i => i
decreasing_by omega

def profile (K : Parameters) (h : Regular T U) (f : Field) (n : ℕ) : Path :=
  fun t => ∑ i ∈ Finset.range (n+1), terms K h f i t

theorem row_congr (K : Parameters) {F G : ℕ → Path} (h : ∀ j ≤ i, F j = G j) :
    row K F i = row K G i := by
  funext t
  unfold row diagonal
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  simp only [pair, h p.1 (by omega), h p.2 (by omega)]

theorem terms_zero (K : Parameters) (h : Regular T U) (f : Field) :
    terms K h f 0 = pull h (start h) f := by rw [terms]

theorem terms_succ (K : Parameters) (h : Regular T U) (f : Field) (i : ℕ) :
    terms K h f (i+1) = duhamel h (row K (terms K h f) i) := by
  rw [terms]
  exact congrArg (duhamel h) (row_congr K (fun j hj => dite_eq_left hj))

theorem initial (K : Parameters) (h : Regular T U) (f : Field) (n : ℕ) :
    profile K h f n 0 = f := by
  unfold profile
  rw [Finset.sum_range_succ']
  have h₁ : ∀ i, terms K h f (i+1) 0 = 0 := fun i => by
    rw [terms_succ, duhamel_zero]
  simp only [h₁, Finset.sum_const_zero, zero_add, terms_zero]
  exact pull_self h (start h) f

theorem row_regular (hK : K.Valid T) {F : ℕ → Path}
    (hf : ∀ j ≤ i, ∀ q : Icc 0 T, SmoothPeriodic (F j q)) (q : Icc 0 T) :
    SmoothPeriodic (row K F i q) := by
  obtain ⟨_,hb,_,_,hr,_,_,ho,_⟩ := hK
  exact diagonal_regular _ _ hb (hr _ q.property) (ho _ q.property) (fun j hj => hf j hj q)

theorem row_family (hK : K.Valid T) {F : ℕ → Path}
    (hf : ∀ j ≤ i, Family (fun s : Icc 0 T => F j s))
    (hp : ∀ j ≤ i, ∀ p : Icc 0 T, Periodic (F j p)) :
    Family (fun s : Icc 0 T => row K F i s) := by
  obtain ⟨_,hb,hδ,hδc,hr,hrc,hν,ho,hoc⟩ := hK
  exact family_diagonal (P := Icc 0 T) (F := fun p j => F j p.val)
    (δ := fun p => K.δ p) (r := fun p => K.r p) (ν := fun p => K.ν p)
    (O := fun p => K.O p) hb (fun p => hδ _ p.property) hδc.domRestrict
    (fun p => hr _ p.property) hrc.domRestrict hν.domRestrict (fun p => ho _ p.property)
    hoc.domRestrict hf hp

theorem terms_family (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f) (i : ℕ) :
    Family (fun s : Icc 0 T => terms K h f i s) ∧ ∀ q : Icc 0 T, Periodic (terms K h f i q) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [terms_zero]
      refine ⟨pull_family h hu _ hf.1, fun q x k => ?_⟩
      rw [pull_eq h _ _ q.property, Function.comp_apply, Function.comp_apply,
        flow_lattice, hf.2]
    | succ i =>
      have hr := row_family (i := i) (F := terms K h f) hK
        (fun j hj => (ih j (Nat.lt_succ_of_le hj)).1)
        (fun j hj => (ih j (Nat.lt_succ_of_le hj)).2)
      have hp : ∀ s ∈ Icc 0 T, Periodic (row K (terms K h f) i s) := by
        intro s hs
        exact (row_regular hK (F := terms K h f) (i := i) (fun j hj q =>
          ⟨(ih j (Nat.lt_succ_of_le hj)).1.slice q,
            (ih j (Nat.lt_succ_of_le hj)).2 q⟩) ⟨s,hs⟩).2
      rw [terms_succ]
      exact ⟨duhamel_family h hu hr, duhamel_periodic h hp⟩

theorem terms_regular (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (i : ℕ) (q : Icc 0 T) : SmoothPeriodic (terms K h f i q) :=
  ⟨(terms_family hK h hu hf i).1.slice q,(terms_family hK h hu hf i).2 q⟩

theorem profile_family (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f) (n : ℕ) :
    Family (fun s : Icc 0 T => profile K h f n s) :=
  family_sum (F := fun (p : Icc 0 T) j => terms K h f j p)
    (I := Finset.range (n+1)) (fun i _ => (terms_family hK h hu hf i).1)

theorem profile_regular (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (n : ℕ) (q : Icc 0 T) : SmoothPeriodic (profile K h f n q) :=
  regular_sum (F := fun j => terms K h f j q) (I := Finset.range (n+1))
    (fun i _ => terms_regular hK h hu hf i q)

end GsqgSingular.BareTangent
