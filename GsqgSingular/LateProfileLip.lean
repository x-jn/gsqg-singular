/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfile
public import GsqgSingular.FirstProfileModulus
public import GsqgSingular.FirstProfileTaylor

@[expose] public section

/-!
# Moving columns of the late packet

For each column subtract the observation height from the graph. A single
comparison at height zero then controls simultaneous changes in the shape,
frequency, horizontal location and height.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile
open GraphLevel FirstProfile

variable {e t u P η B C D : ℝ} {p lam lam' : ℝ → ℝ} {I J : Set ℝ}
  {Z Z' : Event → ℝ}

def offset (Z : Event → ℝ) (lam : ℝ → ℝ) (t : ℝ) (z : Point) (y : ℝ) : ℝ :=
  Z ((t,lam t * z.1),y) - z.2

theorem offset_indicator (Z : Event → ℝ) (lam : ℝ → ℝ) (t : ℝ) (z : Point) :
    {y | 0 < y + offset Z lam t z y} = {y | z.2 < y + Z ((t,lam t*z.1),y)} := by
  ext y
  simp only [mem_ofPred_eq,offset,← add_sub_assoc,sub_pos]

theorem column_offset (p lam : ℝ → ℝ) (Z : Event → ℝ) (t : ℝ) (z : Point) :
    scalarPath p lam Z t z = column p (offset Z lam t z) 0 := by
  change W p lam Z ((t,z.1),z.2) = _
  rw [W_eq_profile,column,profile,profile,offset_indicator]

theorem compare (A : Admissible e I p Z) (A' : Admissible e J p Z')
    (ht : t ∈ I) (hu : u ∈ J) (hP : 0 ≤ P) (hb : ∀ y, |p y| ≤ P)
    {z w : Point} (hη : 0 ≤ η)
    (hd : ∀ y ∈ bands e, |offset Z lam t z y - offset Z' lam' u w y| ≤ η) :
    |scalarPath p lam Z t z - scalarPath p lam' Z' u w| ≤ 8*P*η := by
  rw [column_offset,column_offset]
  have hs (y : ℝ) (hy : p y ≠ 0) : y ∈ bands e :=
    of_not_not fun h => hy (A.support_bands h)
  refine column_compare hP hη hb ?_ (fun y hy => hd y (hs y hy)) ?_ ?_
  · intro y v hy hv
    rw [offset,offset,sub_sub_sub_cancel_right]
    exact vertical_half A ht _ y (hs y hy) v (hs v hv)
  · rw [offset_indicator]
    exact A.integrable_levels ht _ _
  · rw [offset_indicator]
    exact A'.integrable_levels hu _ _

/-- The factor involving the distance from the vertical axis is explicit.
Only the time estimate along the first observed column and a single
horizontal comparison at the second time are required. -/
theorem time_lip (A : Admissible e I p Z) (ht : t ∈ I) (hu : u ∈ I)
    (hP : 0 ≤ P) (hb : ∀ y, |p y| ≤ P)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (z : Point)
    (htm : ∀ y ∈ bands e,
      |Z ((t,lam t*z.1),y) - Z ((u,lam t*z.1),y)| ≤ D*|t-u|)
    (hsp : ∀ y ∈ bands e,
      |Z ((u,lam t*z.1),y) - Z ((u,lam u*z.1),y)| ≤ B*|lam t*z.1 - lam u*z.1|)
    (hl : |lam t-lam u| ≤ C*|t-u|) :
    |scalarPath p lam Z t z - scalarPath p lam Z u z| ≤
      8*P*((D + B*C*|z.1|)*|t-u|) := by
  refine compare A A ht hu hP hb (by positivity) ?_
  intro y hy
  rw [offset,offset,sub_sub_sub_cancel_right]
  refine (abs_sub_le _ (Z ((u,lam t*z.1),y)) _).trans
    ((add_le_add (htm y hy) (hsp y hy)).trans ?_)
  rw [← sub_mul,abs_mul]
  calc
    _ ≤ D*|t-u| + B*(C*|t-u| * |z.1|) := by gcongr
    _ = _ := by ring

/-- Compactness is used only for the vertical labels. The parameter may
include observation time, terminal time, or the trial itself. -/
theorem continuous {X : Type*} [TopologicalSpace X]
    {L : X → ℝ → ℝ} {F : X → Event → ℝ} {s : X → ℝ} {U : X → Set ℝ}
    (A : ∀ a, Admissible e (U a) p (F a)) (hs : ∀ a, s a ∈ U a)
    (hP : 0 < P) (hb : ∀ y, |p y| ≤ P)
    (hc : Continuous fun v : (X × Point) × bands e =>
      F v.1.1 ((s v.1.1,L v.1.1 (s v.1.1)*v.1.2.1),v.2.val)) :
    Continuous fun v : X × Point => scalarPath p (L v.1) (F v.1) (s v.1) v.2 := by
  let _ : CompactSpace (bands e) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  let G : C((X × Point) × bands e,ℝ) :=
    ⟨fun v => offset (F v.1.1) (L v.1.1) (s v.1.1) v.1.2 v.2.val,
      hc.sub continuous_fst.snd.snd⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [Metric.continuousAt_iff'.mp
    (G.curry.continuous.continuousAt (x := a)) (ε/2/(8*P)) (by positivity)] with b h
  rw [Real.dist_eq]
  have he : 8*P*(ε/2/(8*P)) < ε := by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact half_lt_self hε
  refine lt_of_le_of_lt (compare (A b.1) (A a.1) (hs _) (hs _) hP.le hb (by positivity) ?_) he
  intro y hy
  have h' := (ContinuousMap.dist_apply_le_dist
    (f := G.curry b) (g := G.curry a) ⟨y,hy⟩).trans h.le
  rw [Real.dist_eq] at h'
  exact h'

end GsqgSingular.LateProfile
