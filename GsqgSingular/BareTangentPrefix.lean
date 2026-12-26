/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentResult

@[expose] public section

/-!
# Causality on shorter observation intervals

The bodies of the recursive integrals depend on the chosen flow, whose
type includes the right endpoint of the time interval. Uniqueness of the
actual trajectories and the retarded form of each coefficient allow us
to take a single profile even when the estimates stop earlier.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.BareTangent
open TorusFlow

variable {a t S T : ℝ} {U V : Velocity} {F G : Path}

theorem track_prefix (u : Regular S U) (v : Regular T V)
    (h : S ≤ T) (he : EqOn U V (Icc 0 S))
    (ha : a ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (x : Point) :
    track u ⟨a,ha⟩ t x = track v ⟨a,Icc_subset_Icc_right h ha⟩ t x := by
  let p : Icc 0 S := ⟨a,ha⟩
  let q : Icc 0 T := ⟨a,Icc_subset_Icc_right h ha⟩
  have ht' : Trajectory S U (tracePath v q x) := by
    intro s hs
    rw [he hs]
    exact (trace_solves v q x s (Icc_subset_Icc_right h hs)).mono (Icc_subset_Icc_right h)
  exact trajectory_unique u ha (trace_solves u p x) ht'
    ((trace_start u p x).trans (trace_start v q x).symm) ht

theorem pull_prefix (u : Regular S U) (v : Regular T V)
    (h : S ≤ T) (he : EqOn U V (Icc 0 S)) (f : Field) :
    EqOn (pull u (start u) f) (pull v (start v) f) (Icc 0 S) := by
  intro s hs
  rw [pull_eq u _ _ hs, pull_eq v _ _ (Icc_subset_Icc_right h hs)]
  exact funext fun x => congrArg f (track_prefix u v h he hs (start u).property x)

theorem duhamel_prefix (u : Regular S U) (v : Regular T V)
    (h : S ≤ T) (he : EqOn U V (Icc 0 S)) (hg : EqOn F G (Icc 0 S)) :
    EqOn (duhamel u F) (duhamel v G) (Icc 0 S) := by
  intro t ht
  funext x
  rw [duhamel,dite_eq_left ht,duhamel,dite_eq_left (Icc_subset_Icc_right h ht)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  exact congr (hg hs') (track_prefix u v h he ht hs' x)

theorem row_prefix (K : Parameters) {i : ℕ} {f g : ℕ → Path}
    (hf : ∀ j ≤ i, EqOn (f j) (g j) (Icc 0 S)) :
    EqOn (row K f i) (row K g i) (Icc 0 S) := by
  intro t ht
  unfold row diagonal
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  simp only [pair,hf p.1 (by omega) ht,hf p.2 (by omega) ht]

theorem terms_prefix (u : Regular S U) (v : Regular T V)
    (h : S ≤ T) (he : EqOn U V (Icc 0 S)) (K : Parameters) (f : Field) (n : ℕ) :
    EqOn (terms K u f n) (terms K v f n) (Icc 0 S) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [terms_zero,terms_zero]
      exact pull_prefix u v h he f
    | succ i =>
      rw [terms_succ,terms_succ]
      exact duhamel_prefix u v h he (row_prefix K (fun j hj => ih j (Nat.lt_succ_of_le hj)))

theorem profile_prefix (u : Regular S U) (v : Regular T V)
    (h : S ≤ T) (he : EqOn U V (Icc 0 S)) (K : Parameters) (f : Field) (n : ℕ) :
    EqOn (profile K u f n) (profile K v f n) (Icc 0 S) := by
  intro t ht
  exact Finset.sum_congr rfl (fun i _ => terms_prefix u v h he K f i ht)

theorem timeRate_congr (hg : EqOn F G (Icc 0 S)) :
    EqOn (timeRate S F) (timeRate S G) (Icc 0 S) := by
  intro s hs
  funext x
  exact derivWithin_congr (fun t ht => congrFun (hg ht) x) (congrFun (hg hs) x)

theorem residual_congr (a : ℝ) (K : Parameters) (U : Velocity)
    (hg : EqOn F G (Icc 0 S)) : EqOn (residual S a K U F) (residual S a K U G) (Icc 0 S) := by
  intro s hs
  funext x
  unfold residual
  rw [hg hs]
  exact congrArg (· + _) (congrFun (timeRate_congr hg hs) x)

theorem bareEstimate.congr {K : Parameters} {u : Regular S U} {q : ℝ} {m : ℕ}
    {f : Field} {E : Set Point} (h : bareEstimate K u a q m f E F)
    (hg : EqOn F G (Icc 0 S)) : bareEstimate K u a q m f E G := by
  obtain ⟨h₀,hf,hr,hd,hp,hs⟩ := h
  have h₁ : (fun s : Icc 0 S => G s) = (fun s : Icc 0 S => F s) :=
    funext fun s => (hg s.property).symm
  have h₂ : (fun s : Icc 0 S => timeRate S G s) = (fun s : Icc 0 S => timeRate S F s) :=
    funext fun s => (timeRate_congr hg s.property).symm
  refine ⟨(hg (left_mem_Icc.mpr u.positive.le)).symm.trans h₀,h₁.symm ▸ hf,h₂.symm ▸ hr,
    ?_,?_,?_⟩
  · intro s k x v
    rw [← timeRate_congr hg s.property]
    exact (hd s k x v).congr_of_mem (fun t ht => by rw [hg ht]) s.property
  · intro W hw c hc s x hx
    rw [← hg s.property]
    exact hp W hw c hc s x hx
  · intro s
    rw [← residual_congr a K U hg s.property,← hg s.property]
    exact hs s

/-- The same closed-time estimate is valid for a profile defined with
a later endpoint, including the estimates on its one-sided derivatives. -/
theorem bareEstimate.extend {K : Parameters} {u : Regular S U} {q : ℝ} {m n : ℕ}
    {f : Field} {E : Set Point} (hp : bareEstimate K u a q m f E (profile K u f n))
    (v : Regular T V) (h : S ≤ T) (he : EqOn U V (Icc 0 S)) :
    bareEstimate K u a q m f E (profile K v f n) :=
  hp.congr (profile_prefix u v h he K f n)

end GsqgSingular.BareTangent
