/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCell
public import GsqgSingular.OldFlowForcing
public import GsqgSingular.Quotient

@[expose] public section

/-!
# Lifted and intrinsic piecewise paths on the torus

Arcs may be given in different lifts. The connecting jumps are charged
their Euclidean distance on the torus. The chosen representative in the
half-open cell is proved to minimize this distance.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MeasureTheory MovingFrame
open GsqgSingular.Quotient (Torus project rep project_rep rep_mem project_eq_iff)
set_option maxRecDepth 4096

variable {U : Velocity} {k : ℝ → ℝ} {a b c m : ℝ} {X F : ℝ → Point}
    {d : ℝ → ℝ} {x y : Torus} {p q : Point}

def torusLength (x : Torus) := normE (rep x)

theorem torusLength_nonneg (x : Torus) : 0 ≤ torusLength x := normE_nonneg _

theorem torusLength_min (p : Point) : torusLength (project p) ≤ normE p := by
  let u := rep (project p)
  have hu : u ∈ cell := rep_mem _
  obtain ⟨n,hn⟩ := (project_eq_iff p u).mp (project_rep _).symm
  have he := sub_eq_iff_eq_add'.mp hn.symm
  change normE u ≤ normE p
  rw [he]
  apply le_of_sq_le_sq _ (normE_nonneg _)
  rw [normE_sq,normE_sq]
  exact add_le_add (sq_le_sq.mpr (scalar_lift (r := u.1)
    (abs_le.mpr ⟨hu.1.1,hu.2.1⟩) n.1).1)
    (sq_le_sq.mpr (scalar_lift (r := u.2) (abs_le.mpr ⟨hu.1.2,hu.2.2⟩) n.2).1)

theorem torusLength_le_iff (x : Torus) (r : ℝ) :
    torusLength x ≤ r ↔ ∃ p, project p = x ∧ normE p ≤ r := by
  constructor
  · exact fun h => ⟨rep x,project_rep _,h⟩
  rintro ⟨p,rfl,h⟩
  exact (torusLength_min p).trans h

theorem torusLength_triangle (x y : Torus) :
    torusLength y ≤ torusLength x + torusLength (y-x) := by
  refine (torusLength_le_iff _ _).mpr ⟨rep x + rep (y-x),?_,normE_add _ _⟩
  rw [map_add,project_rep,project_rep]
  abel

theorem Piece.translate (h : Piece U k a b X F d)
    (hu : ∀ t ∈ Icc a b, Periodic (U t)) (n : Mode) :
    Piece U k a b (fun t => X t + lattice n) F d := by
  have hc : LipschitzOnWith 0 (fun _ : ℝ => lattice n) (uIcc a b) := by
    intro x _ y _
    simp
  refine ⟨h.time,h.path.add hc.absolutelyContinuousOnInterval,h.density,h.nonneg,h.force,?_⟩
  filter_upwards [h.deriv] with t ht htime
  rw [hu _ htime]
  exact (ht htime).add_const _

/-- An arc comes with a continuous lift on its own time interval.
Concatenation imposes equality of endpoints only on the torus. -/
inductive TorusReach (U : Velocity) (k : ℝ → ℝ) : ℝ → Torus → ℝ → Torus → ℝ → Prop
  | arc {a b : ℝ} {X F : ℝ → Point} {d : ℝ → ℝ} (h : Piece U k a b X F d) :
      TorusReach U k a (project (X a)) b (project (X b)) (∫ t in a..b, d t)
  | jump {a : ℝ} {x y : Torus} {m : ℝ} (hm : 0 ≤ m)
      (he : torusLength (y-x) ≤ k a * m) : TorusReach U k a x a y m
  | trans {a b c : ℝ} {x y z : Torus} {m n : ℝ}
      (h : TorusReach U k a x b y m) (h' : TorusReach U k b y c z n) :
      TorusReach U k a x c z (m+n)

theorem Reach.torus (h : Reach U k a p b q m) :
    TorusReach U k a (project p) b (project q) m := by
  induction h with
  | arc h => exact .arc h
  | jump hm he =>
    refine .jump hm ?_
    rw [← map_sub]
    exact (torusLength_min _).trans he
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem TorusReach.time (h : TorusReach U k a x b y m) : a ≤ b := by
  induction h with
  | arc h => exact h.time
  | jump => exact le_rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem TorusReach.lift (h : TorusReach U k a x b y m) :
    (∀ t ∈ Icc a b, Periodic (U t)) → ∀ p, project p = x →
      ∃ q, project q = y ∧ Reach U k a p b q m := by
  induction h with
  | @arc a b X F d hp =>
    intro hu p hx
    obtain ⟨n,hn⟩ := (project_eq_iff _ _).mp hx
    rw [sub_eq_iff_eq_add'.mp hn.symm]
    exact ⟨X b+lattice n,by simp [map_add],.arc (hp.translate hu n)⟩
  | @jump a x y m hm he =>
    intro _ p hx
    refine ⟨p+rep (y-x),?_,.jump hm ?_⟩
    · rw [map_add,hx,project_rep]
      abel
    · rw [add_sub_cancel_left]
      exact he
  | @trans a b c x y z m n h₁ h₂ ih₁ ih₂ =>
    intro hu p hx
    obtain ⟨q,hq,hpq⟩ := ih₁ (fun _ ht => hu _ (Icc_subset_Icc_right h₂.time ht)) p hx
    obtain ⟨r,hr,hqr⟩ := ih₂ (fun _ ht => hu _ (Icc_subset_Icc_left h₁.time ht)) q hq
    exact ⟨r,hr,.trans hpq hqr⟩

theorem torusReach_iff (hu : ∀ t ∈ Icc a b, Periodic (U t)) :
    TorusReach U k a x b y m ↔ ∃ q, project q = y ∧ Reach U k a (rep x) b q m := by
  constructor
  · exact fun h => h.lift hu _ (project_rep _)
  rintro ⟨q,rfl,h⟩
  simpa only [project_rep] using h.torus

end GsqgSingular.OldFlow
end
