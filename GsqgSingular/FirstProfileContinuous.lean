/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileLift
public import GsqgSingular.FirstProfileModulus
public import GsqgSingular.TrialDomain

@[expose] public section

/-!
# Continuous dependence of the first profile and matrix on trial data

Only uniform convergence of graph values is required. The spatially
smooth initial values lie in a single compact Schauder window, so their
pointwise continuity supplies continuity in the full smooth topology.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel FirstScale SmoothStability
open scoped Real ContDiff Topology

variable {α P Q T f e δ B b : ℝ} {X : Type*} [TopologicalSpace X]
  {Z : X → Event → ℝ} {p : ℝ → ℝ} {K : ℕ → ℝ}

def UniformGraph (e T : ℝ) (Z : X → Event → ℝ) : Prop :=
  ∀ a : X × Icc (0:ℝ) T, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b : X × Icc (0:ℝ) T in 𝓝 a, ∀ x : ℝ, ∀ y ∈ bands e,
      |Z b.1 ((b.2.val-T,x),y) - Z a.1 ((a.2.val-T,x),y)| ≤ ε

theorem uniformGraph (hQ : 0 < Q)
    (hper : ∀ i, ∀ s ∈ Icc (-T) 0, ∀ y ∈ bands e,
      Function.Periodic (fun x => Z i ((s,x),y)) Q)
    (hc : Continuous (fun z : (X × Icc (0:ℝ) T) × (Icc (-(Q/2)) (Q/2) × bands e) =>
      Z z.1.1 ((z.1.2.val-T,z.2.1.val),z.2.2.val))) :
    UniformGraph e T Z := by
  let _ : CompactSpace (bands e) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  let F : C((X × Icc (0:ℝ) T) × (Icc (-(Q/2)) (Q/2) × bands e),ℝ) := ⟨_,hc⟩
  intro a ε hε
  filter_upwards [Metric.continuousAt_iff'.mp
    (F.curry.continuous.continuousAt (x := a)) ε hε] with b hb
  intro x y hy
  let x' : Icc (-(Q/2)) (Q/2) := ⟨GraphLevel.center hQ x,abs_le.mp (abs_center hQ x)⟩
  have hx (i : X × Icc (0:ℝ) T) : F.curry i (x',⟨y,hy⟩) = Z i.1 ((i.2.val-T,x),y) := by
    obtain ⟨m,hm⟩ := center_translates hQ x
    have h := (hper i.1 _ (first_mem i.2.property) y hy).zsmul m (x-m • Q)
    rw [sub_add_cancel,hm] at h
    exact h.symm
  have h₁ := (ContinuousMap.dist_apply_le_dist
    (f := F.curry b) (g := F.curry a) (x',⟨y,hy⟩)).trans hb.le
  rwa [hx,hx,Real.dist_eq] at h₁

theorem profile_uniform (hP : 0 < P)
    (A : ∀ i, Admissible e (Icc (-T) 0) p (Z i)) (hB : 0 < B) (hb : ∀ y, |p y| ≤ B)
    (hc : UniformGraph e T Z) (f δ : ℝ)
    (a : X × Icc (0:ℝ) T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : X × Icc (0:ℝ) T in 𝓝 a, ∀ z,
      |scalar hP T f δ p (Z b.1) b.2 z - scalar hP T f δ p (Z a.1) a.2 z| ≤ ε := by
  filter_upwards [hc a (ε/(8*B)) (by positivity)] with b h
  intro z
  exact (scalar_compare hP (A b.1) (A a.1) b.2.property a.2.property hB.le
    (by positivity) hb (vertical_half (A b.1) (first_mem b.2.property)) h f δ z).trans_eq
      (mul_div_cancel₀ _ (by positivity))

theorem profile_continuous (hP : 0 < P)
    (A : ∀ i, Admissible e (Icc (-T) 0) p (Z i)) (hB : 0 < B) (hb : ∀ y, |p y| ≤ B)
    (hc : UniformGraph e T Z) (f δ : ℝ) (z : Point) :
    Continuous fun a : X × Icc (0:ℝ) T => scalar hP T f δ p (Z a.1) a.2 z := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [profile_uniform hP A hB hb hc f δ a _ (half_pos hε)] with b h
  rw [Real.dist_eq]
  exact (h z).trans_lt (half_lt_self hε)

theorem matrix_continuous (ha : 1 < α) (hu : α < 2)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π) (hT : 0 < T)
    (A : ∀ i, Admissible e (Icc (-T) 0) p (Z i)) (hn : Normalized e p)
    (hB : 0 < B) (hb : ∀ y, |p y| ≤ B) (hc : UniformGraph e T Z)
    (hz : ∀ i, ∀ s ∈ Icc (-T) 0, ∀ x, ∀ y ∈ bands e, |Z i ((s,x),y)| ≤ 1/32)
    (hg : ∀ i, ∀ t ∈ Icc 0 T, SmoothPeriodic (scalar hP T f δ p (Z i) t)) :
    Continuous fun a : X × Icc (0:ℝ) T =>
      jac α (δ^α • scalar hP T f δ p (Z a.1) a.2) := by
  obtain ⟨C,hC,H⟩ := jac_diff_bound ha hu
  have hp (a : X × Icc (0:ℝ) T) (x : Point) (hx : |x.2| ≤ 17/20 * δ) :
      scalar hP T f δ p (Z a.1) a.2 x = 1 :=
    (scalar_shape hP hw hδ hs hT (A a.1) hn a.2.property
      (hz _ _ (first_mem a.2.property)) f x).1 hx
  apply continuous_iff_continuousAt.mpr
  intro a
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [profile_uniform hP A hB hb hc f δ a (ε/2/C) (by positivity)] with b h
  rw [dist_eq_norm]
  have he := H hδ (by positivity) (hg _ _ b.2.property) (hg _ _ a.2.property) h
    (fun x hx => (hp b x hx).trans (hp a x hx).symm)
  rw [mul_div_cancel₀ _ hC.ne'] at he
  exact he.trans_lt (half_lt_self hε)

theorem jet_bound (p : Smooth) (w : List Bool) (x : cell) :
    ‖jet w p x‖ ≤ ‖iteratedFDeriv ℝ w.length p.val x.val‖ := by
  induction w generalizing p with
  | nil => simp [jet,onCell]
  | cons d w ih =>
    rw [Spatial.jet_cons,List.length_cons]
    refine (ih (Spatial.diff d p)).trans ?_
    have h := norm_iteratedFDeriv_clm_apply_const (n := w.length) (x := x.val)
      (c := Spatial.dir d) (p.regular.1.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv,show ‖Spatial.dir d‖ = 1 by cases d <;>
      simp [Spatial.dir,Prod.norm_def],one_mul] at h
    exact h

theorem box_mem (hδ : 0 < δ) (hd : δ ≤ 1) (hK : ∀ i, 0 ≤ K i)
    (g : Smooth) (hr : ∀ z, g.val z ∈ Icc (0:ℝ) 1) (he : Function.Even g.val)
    (hp : g.val 0 = 1)
    (hb : ∀ i : ℕ, ∀ z, δ^i * ‖iteratedFDeriv ℝ i g.val z‖ ≤ K i) :
    g ∈ (TrialUpdate.box b δ K 0).profiles := by
  refine (TrialUpdate.box_mem hδ hd g).mpr ⟨hr,he,hp,?_⟩
  intro w
  change δ^w.length * ‖jet w g‖ ≤ K w.length
  rw [← le_div_iff₀' (pow_pos hδ _)]
  apply (ContinuousMap.norm_le _ (div_nonneg (hK _) (pow_pos hδ _).le)).mpr
  intro x
  exact (jet_bound g w x).trans ((le_div_iff₀' (pow_pos hδ _)).mpr (hb w.length x))

theorem smooth_continuous {W : Schauder.Window} {F : X → Smooth}
    (h : TrialUpdate.ready W F) : Continuous F := by
  let E : W.profiles → Point → ℝ := fun g => g.val.val
  have he : Continuous E :=
    continuous_pi fun x => (Schauder.continuous_value x).comp continuous_subtypeVal
  have hi : Function.Injective E := fun _ _ heq => Subtype.ext (Spatial.ext heq)
  let G := fun x => (⟨F x,h.1 x⟩ : W.profiles)
  have hc : Continuous G := (he.isClosedEmbedding hi).toIsEmbedding.continuous_iff.mpr
    (continuous_pi h.2)
  exact continuous_subtypeVal.comp hc

def initial (hP : 0 < P) (T f δ : ℝ) (p : ℝ → ℝ) (Z : X → Event → ℝ)
    (hg : ∀ i, SmoothPeriodic (scalar hP T f δ p (Z i) 0)) (i : X) : Smooth :=
  ⟨_,hg i⟩

theorem initial_ready (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : δ * P = 2*π) (hT : 0 < T) (hK : ∀ i, 0 ≤ K i)
    (A : ∀ i, Admissible e (Icc (-T) 0) p (Z i)) (hn : Normalized e p)
    (hB : 0 < B) (hb : ∀ y, |p y| ≤ B) (hc : UniformGraph e T Z)
    (hz : ∀ i, ∀ x, ∀ y ∈ bands e, |Z i ((-T,x),y)| ≤ 1/32)
    (he : ∀ i, ∀ x, ∀ y ∈ bands e, Z i ((-T,-x),-y) = -Z i ((-T,x),y))
    (hg : ∀ i, SmoothPeriodic (scalar hP T f δ p (Z i) 0))
    (hj : ∀ i, ∀ m : ℕ, ∀ z,
      δ^m * ‖iteratedFDeriv ℝ m (scalar hP T f δ p (Z i) 0) z‖ ≤ K m) :
    TrialUpdate.ready (TrialUpdate.box b δ K 0) (initial hP T f δ p Z hg) := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  constructor
  · intro i
    refine box_mem hδ hd hK _ (scalar_range hP hT (A i) hn ht f δ)
      (scalar_even hP hw hT (A i) hn ht (by simpa only [zero_sub] using he i) f δ) ?_ (hj i)
    exact (scalar_shape hP hw hδ hs hT (A i) hn ht (by simpa only [zero_sub] using hz i)
      f 0).1 (by simp; positivity)
  · intro z
    exact (profile_continuous hP A hB hb hc f δ z).comp
      (continuous_id.prodMk (continuous_const (y := (⟨0,ht⟩ : Icc (0:ℝ) T))))

end GsqgSingular.FirstProfile
