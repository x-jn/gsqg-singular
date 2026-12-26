/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSegment

@[expose] public section

/-!
# Preservation under closed convex hulls

All entrywise tests apply before taking the hull. This includes the
old shear entry, the simultaneous bound on both vertical entries, and
the trace-free identity.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame

private structure Test (f : Mat → ℝ) : Prop where
  cont : Continuous f
  affine : ∀ x y : Mat, ∀ a b : ℝ, a+b = 1 → f (a • x + b • y) = a*f x + b*f y

variable {S : Set Mat} {P : Mat} {f g : Mat → ℝ} {T K η z E B : ℝ}

private theorem Test.affine_image (h : Test f) (k c : ℝ) :
    Test (fun x => k * f x + c) := by
  refine ⟨(continuous_const.mul h.cont).add continuous_const,?_⟩
  intro x y a b hab
  rw [h.affine x y a b hab]
  linarith only [congrArg (fun r : ℝ => r*c) hab]

private theorem Test.mix (h : Test f) {x y : Mat} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    |f (a • x + b • y)| ≤ a * |f x| + b * |f y| := by
  rw [h.affine x y a b hab]
  exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])

private theorem Test.hull (h : Test f) (hp : P ∈ OldFlow.hull S) (hs : ∀ x ∈ S, |f x| ≤ K) :
    |f P| ≤ K := by
  have hc : Convex ℝ {x | |f x| ≤ K} := by
    intro x hx y hy a b ha hb hab
    exact (h.mix ha hb hab).trans ((add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul]))
  exact hull_subset hc (isClosed_le h.cont.abs continuous_const) (fun _ h' => hs _ h') hp

private theorem Test.sum_hull (h : Test f) (h' : Test g) (hp : P ∈ OldFlow.hull S)
    (hs : ∀ x ∈ S, |f x| + |g x| ≤ K) : |f P| + |g P| ≤ K := by
  have hc : Convex ℝ {x | |f x| + |g x| ≤ K} := by
    intro x hx y hy a b ha hb hab
    have hx' : |f x| + |g x| ≤ K := hx
    have hy' : |f y| + |g y| ≤ K := hy
    refine (add_le_add (h.mix ha hb hab) (h'.mix ha hb hab)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hy' hb,
      congrArg (fun r : ℝ => r*K) hab]
  exact hull_subset hc (isClosed_le (h.cont.abs.add h'.cont.abs) continuous_const)
    (fun _ h' => hs _ h') hp

theorem hull_traceless (hp : P ∈ OldFlow.hull S) (hs : ∀ x ∈ S, traceless x) : traceless P := by
  have ht : Test (fun x : Mat => (x (1,0)).1 + (x (0,1)).2) := by
    refine ⟨by fun_prop,?_⟩
    intro x y a b _
    simp only [mat_add,mat_smul,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  exact abs_nonpos_iff.mp (ht.hull hp fun x hx => abs_nonpos_iff.mpr (hs x hx))

variable {M : ℝ → Mat} (F : Frame T M) (t : ℝ)

def localEntry (P : Mat) : Entries :=
  entries (relativeMatrix F (N := fun _ => P) t)

private theorem local_tests :
    Test (fun P => (localEntry F t P).a) ∧ Test (fun P => (localEntry F t P).b) ∧
    Test (fun P => (localEntry F t P).c) ∧ Test (fun P => (localEntry F t P).d) := by
  have h (x : Point) (L : Point →L[ℝ] ℝ) : Test (fun P : Mat =>
      L (relativeMatrix F (N := fun _ => P) t x)) := by
    change Test (fun P : Mat => L (transpose (F.e t) (P (rotation (F.e t) x)) -
      chi (M t) (F.e t) • x - omega (M t) (F.e t) • J x))
    refine ⟨by fun_prop,?_⟩
    intro P Q a b hab
    simp only [mat_add,mat_smul,map_add,
      map_smul,map_sub,smul_eq_mul]
    linarith only [congrArg (fun r : ℝ => r*chi (M t) (F.e t)*L x) hab,
      congrArg (fun r : ℝ => r*omega (M t) (F.e t)*L (J x)) hab]
  exact ⟨h (1,0) (.fst ℝ ℝ ℝ),h (0,1) (.fst ℝ ℝ ℝ),
    h (1,0) (.snd ℝ ℝ ℝ),h (0,1) (.snd ℝ ℝ ℝ)⟩

theorem channel_hull (hp : P ∈ OldFlow.hull S)
    (hs : ∀ x ∈ S, Channel (localEntry F t x) η z E) :
    Channel (localEntry F t P) η z E := by
  obtain ⟨ha,hb,hc,hd⟩ := local_tests F t
  refine ⟨ha.hull hp (fun _ h => (hs _ h).diag₁),hd.hull hp (fun _ h => (hs _ h).diag₂),
    ?_,hc.hull hp (fun _ h => (hs _ h).lower)⟩
  simpa only [add_zero] using (hb.affine_image η 0).hull hp
    (K := z+E) (fun _ h => by simpa only [add_zero] using (hs _ h).upper)

theorem shear_hull {χ : ℝ} (hp : P ∈ OldFlow.hull S)
    (hs : ∀ x ∈ S, Shear (localEntry F t x) χ B E) :
    Shear (localEntry F t P) χ B E := by
  obtain ⟨ha,hb,hc,hd⟩ := local_tests F t
  refine ⟨ha.hull hp (fun _ h => (hs _ h).first),hb.hull hp (fun _ h => (hs _ h).upper),?_⟩
  simpa only [one_mul] using hc.sum_hull (hd.affine_image 1 (2*χ)) hp (K := E)
    (fun _ h => by simpa only [one_mul] using (hs _ h).second)

end GsqgSingular.OldFlow
end
