/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentSeries

@[expose] public section

/-!
# Geometric properties of the finite expansion
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.BareTangent
open TorusFlow

variable {T : ℝ} {U : Velocity} {K : Parameters} {D : Set Point} {f : Field}

theorem terms_support (K : Parameters) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hd : IsClosed D)
    (hs : tsupport f ⊆ D) (i : ℕ) (q : Icc 0 T) :
    tsupport (terms K h f i q) ⊆ transported h D q := by
  induction i using Nat.strong_induction_on generalizing q with
  | ind i ih =>
    cases i with
    | zero =>
      rw [terms_zero, pull_eq h _ _ q.property]
      refine closure_minimal ?_ (transported_closed h hu hd q)
      intro x hx
      exact (transported_mem h D q x).mpr (hs (subset_closure hx))
    | succ i =>
      rw [terms_succ]
      refine duhamel_support h hu hd ?_ q
      intro p
      exact diagonal_support _ _ _ _ _ (F := fun j => terms K h f j p)
        (i := i) (transported_closed h hu hd p)
        (fun j hj => ih j (Nat.lt_succ_of_le hj) p)

theorem profile_support (K : Parameters) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hd : IsClosed D)
    (hs : tsupport f ⊆ D) (n : ℕ) (q : Icc 0 T) :
    tsupport (profile K h f n q) ⊆ transported h D q :=
  support_sum (F := fun i => terms K h f i q) (I := Finset.range (n+1))
    (transported_closed h hu hd q) (fun i _ => terms_support K h hu hd hs i q)

theorem terms_even (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (ho : ∀ t ∈ Icc 0 T, ∀ x, U t (-x) = -U t x)
    (hf : SmoothPeriodic f) (he : ∀ x, f (-x) = f x)
    (i : ℕ) (q : Icc 0 T) (x : Point) : terms K h f i q (-x) = terms K h f i q x := by
  induction i using Nat.strong_induction_on generalizing q x with
  | ind i ih =>
    cases i with
    | zero =>
      rw [terms_zero, pull_eq h _ _ q.property, Function.comp_apply, Function.comp_apply,
        flow_odd _ _ _ ho, he]
    | succ i =>
      rw [terms_succ]
      refine duhamel_even h ho ?_ q x
      intro s hs y
      unfold row diagonal
      rw [Finset.sum_apply, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro p hp
      have he' := Finset.mem_antidiagonal.mp hp
      have hf' (j : ℕ) := terms_regular hK h hu hf j ⟨s,hs⟩
      obtain ⟨ha,hb,hδ,_,hr,_,_,hO,_⟩ := hK
      simp only [pair, Pi.smul_apply]
      rw [interaction_even ha hb (hδ _ hs) (hr _ hs) (hO _ hs) (hf' p.1) (hf' p.2)
        (ih p.1 (by omega) ⟨s,hs⟩) (ih p.2 (by omega) ⟨s,hs⟩)]

theorem profile_even (hK : K.Valid T) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (ho : ∀ t ∈ Icc 0 T, ∀ x, U t (-x) = -U t x)
    (hf : SmoothPeriodic f) (he : ∀ x, f (-x) = f x)
    (n : ℕ) (q : Icc 0 T) (x : Point) : profile K h f n q (-x) = profile K h f n q x := by
  unfold profile
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => terms_even hK h hu ho hf he i q x)

theorem terms_plateau (K : Parameters) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hd : IsOpen D) {c : ℝ}
    (hc : ∀ x ∈ D, f x = c) (i : ℕ) (q : Icc 0 T) {x : Point} (hx : x ∈ transported h D q) :
    terms K h f i q x = if i = 0 then c else 0 := by
  induction i using Nat.strong_induction_on generalizing q x with
  | ind i ih =>
    cases i with
    | zero =>
      rw [terms_zero, pull_eq h _ _ q.property, Function.comp_apply, ite_eq_left rfl]
      exact hc _ ((transported_mem h D q x).mp hx)
    | succ i =>
      rw [terms_succ, ite_eq_right (Nat.succ_ne_zero _)]
      refine duhamel_vanish h ?_ q hx
      intro p y hy
      unfold row diagonal
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero ?_
      intro j hj
      have he := Finset.mem_antidiagonal.mp hj
      have ht : terms K h f j.2 p =ᶠ[𝓝 y] (fun _ => if j.2 = 0 then c else 0) := by
        filter_upwards [(transported_open h hu hd p).mem_nhds hy] with z hz
        exact ih j.2 (by omega) p hz
      rw [pair, Pi.smul_apply, interaction_zero_on_const _ _ _ _ _ ht, smul_zero]

theorem profile_plateau (K : Parameters) (h : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hd : IsOpen D) {c : ℝ}
    (hc : ∀ x ∈ D, f x = c) (n : ℕ) (q : Icc 0 T) {x : Point} (hx : x ∈ transported h D q) :
    profile K h f n q x = c := by
  unfold profile
  rw [Finset.sum_apply]
  simp_rw [fun i => terms_plateau K h hu hd hc i q hx]
  simp

end GsqgSingular.BareTangent
