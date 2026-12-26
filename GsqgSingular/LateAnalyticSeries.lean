/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs

@[expose] public section

/-!
# A marked input in the nonlinear graph difference
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {n : ℕ}

/-- Entries before i use x, the marked entry uses x-y, subsequent entries use y. -/
def mark (x y : X) (i j : Fin n) := if j = i then x-y else if j < i then x else y

theorem telescope (F : ContinuousMultilinearMap ℂ (fun _ : Fin n => X) Y) (x y : X) :
    F (fun _ => x) - F (fun _ => y) = ∑ i : Fin n, F (mark x y i) := by
  let V := fun (i : ℕ) (j : Fin n) => if j.val < i then x else y
  let H := fun i => F (V i)
  have h (i : Fin n) : F (mark x y i) = H (i.val+1) - H i.val := by
    have hxy : mark x y i = Function.update (V i.val) i (x-y) := by
      funext j
      by_cases he : j = i
      · subst j
        simp [mark]
      rw [Function.update_of_ne he,mark,ite_eq_right he]
      rfl
    have hx : Function.update (V i.val) i x = V (i.val+1) := by
      funext j
      by_cases he : j = i
      · subst j
        simp [V]
      rw [Function.update_of_ne he]
      dsimp only [V]
      split_ifs <;> first | rfl | omega
    have hy : Function.update (V i.val) i y = V i.val := by
      funext j
      by_cases he : j = i
      · subst j
        simp [V]
      rw [Function.update_of_ne he]
    rw [hxy,F.map_update_sub,hx,hy]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => H (i+1) - H i),Finset.sum_range_sub]
  simp [H,V]

variable {P : Moving} (S : Stretch P) {G : Grid} {K ε : ℝ} {m : ℕ}
    (D : KernelData ε m)

theorem Qterm_sub (n : ℕ) (u v : P.Paths G K (domain ε) m) :
    S.Qterm D n (fun _ => u) - S.Qterm D n (fun _ => v) =
       ∑ i : Fin (n+2), S.Qterm D n (mark u v i) := by
  have he (i : Fin (n+2)) :
      (fun j => S.toPlain (mark u v i j)) = mark (S.toPlain u) (S.toPlain v) i := by
    funext j
    unfold mark
    split_ifs <;> simp
  unfold Qterm
  simp only [he, ← map_sub, ← map_sum]
  rw [telescope]

theorem Q_marked {u v : P.Paths G K (domain ε) m}
    (hu : 8 * ‖S.toPlain u‖ < 1) (hv : 8 * ‖S.toPlain v‖ < 1) :
    HasSum (fun n => ∑ i : Fin (n+2), S.Qterm D n (mark u v i))
      (S.Q D u - S.Q D v) := by
  simpa only [S.Qterm_sub] using S.Q_sub_hasSum D hu hv

omit [NormedSpace ℂ X] in
theorem mark_add (f v : X) (i j : Fin n) :
    mark (f+v) f i j = if j = i then v else if j < i then f+v else f := by
  simp [mark]

end GsqgSingular.LateGraph.Moving.Stretch
