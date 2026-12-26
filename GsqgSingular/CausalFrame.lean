/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalScalar
public import GsqgSingular.FirstStretch
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Causal projection in the moving frame

Here the inputs are arbitrary jointly continuous families on the cylinder
and the outputs are paths of actual continuous linear maps on the plane.
The discrepancy and the constrained size use the same entrywise bounds
as the first stretch estimates. None of the prefix results require the
prefix to reach the start of the terminal interval.
-/

noncomputable section

open Set
open scoped NNReal
namespace GsqgSingular.Causal

variable {X : Type*} [TopologicalSpace X] {T a ρ L : ℝ}

private theorem bundled_retraction (p : Time T) (r l : ℝ≥0) :
    ∃ Q : Scalar T → Scalar T, Continuous Q ∧ PrefixStable Q ∧
      (∀ f t, |Q f t| ≤ r) ∧ (∀ f, LipschitzOnWith l (Q f) (Ici p)) ∧
      ∀ (b : Time T) (f : Scalar T), (∀ t ≤ b, |f t| ≤ r) →
        LipschitzOnWith l f (Icc p b) → EqOn (Q f) f (Iic b) :=
  ⟨project p r l, (project_nonexpansive p r l).continuous, project_stable p r l,
    project_bounded p r l, project_lipschitz p r l, fun _ _ => project_fixed⟩

private theorem bundled_input (A : X → ℝ → ℝ)
    (hc : Continuous fun v : X × Time T => A v.1 v.2) :
    ∃ g : X → Scalar T, Continuous g ∧ ∀ (x : X) (t : Time T), g x t = A x t :=
  let g : C(X, Scalar T) := (⟨fun v => A v.1 v.2, hc⟩ : C(X × Time T, ℝ)).curry
  ⟨g, g.continuous, fun _ _ => rfl⟩

/-- Projection of one entry, including nonexpansiveness on every prefix. -/
theorem scalar_projection (ha : a ∈ Icc 0 T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (A : X → ℝ → ℝ) (hc : Continuous fun v : X × Icc (0 : ℝ) T => A v.1 v.2) :
    ∃ R : X → ℝ → ℝ, Continuous (fun v : X × Icc (0 : ℝ) T => R v.1 v.2) ∧
      (∀ x y b, b ∈ Icc 0 T → ∀ d, (∀ t ∈ Icc 0 b, |A x t - A y t| ≤ d) →
        |R x b - R y b| ≤ d) ∧
      ∀ x, ContinuousOn (R x) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, |R x t| ≤ ρ) ∧
        (∀ s ∈ Icc a T, ∀ t ∈ Icc a T, |R x s - R x t| ≤ L * |s - t|) ∧
        ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, |A x t| ≤ ρ) →
          (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |A x s - A x t| ≤ L * |s - t|) →
          EqOn (R x) (A x) (Icc 0 b) := by
  let p : Time T := ⟨a, ha⟩
  let r : ℝ≥0 := ⟨ρ, hρ⟩
  let l : ℝ≥0 := ⟨L, hL⟩
  obtain ⟨g, hg, hge⟩ := bundled_input A hc
  obtain ⟨Q, hQ, hst, hbd, hlp, hfx⟩ := bundled_retraction p r l
  let P : X → Scalar T := fun x => Q (g x)
  have hP : Continuous P := hQ.comp hg
  have hT := ha.1.trans ha.2
  let R : X → ℝ → ℝ := fun x t => P x (projIcc 0 T hT t)
  have he (x : X) (t : ℝ) (ht : t ∈ Icc 0 T) : R x t = P x ⟨t, ht⟩ := by
    simp only [R, projIcc_of_mem hT ht]
  have hPc : Continuous (fun v : X × Time T => P v.1 v.2) :=
    (hP.comp continuous_fst).eval continuous_snd
  have hRc : Continuous (fun v : X × Time T => R v.1 v.2) :=
    hPc.congr (fun v => (he v.1 v.2 v.2.property).symm)
  refine ⟨R, hRc, ?_, fun x => ⟨continuousOn_iff_continuous_domRestrict.mpr
    (hRc.comp (continuous_const.prodMk continuous_id)), ?_, ?_, ?_⟩⟩
  · intro x y b hb d hd
    rw [he x b hb, he y b hb, ← Real.dist_eq]
    refine hst (f := g x) (g := g y) (t := ⟨b, hb⟩) (d := d) ?_
    intro s hs
    rw [Real.dist_eq, hge, hge]
    exact hd s ⟨s.property.1, hs⟩
  · intro t ht
    rw [he x t ht]
    exact hbd (g x) ⟨t, ht⟩
  · intro s hs t ht
    have hs' : s ∈ Icc 0 T := ⟨ha.1.trans hs.1, hs.2⟩
    have ht' : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2⟩
    rw [he x s hs', he x t ht']
    have hv := (hlp (g x)).dist_le_mul ⟨s, hs'⟩ hs.1 ⟨t, ht'⟩ ht.1
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hv
    exact hv
  · intro b hb hB hD t ht
    have hbnd : ∀ s ≤ (⟨b, hb⟩ : Time T), |g x s| ≤ r := by
      intro s hs
      rw [hge]
      exact hB s ⟨s.property.1, hs⟩
    have hlip : LipschitzOnWith l (g x) (Icc p ⟨b, hb⟩) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs u hu => ?_
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hge, hge]
      exact hD s ⟨hs.1, hs.2⟩ u ⟨hu.1, hu.2⟩
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hb.2⟩
    rw [he x t ht']
    exact (hfx ⟨b, hb⟩ (g x) hbnd hlip
      (show (⟨t, ht'⟩ : Time T) ∈ Iic ⟨b, hb⟩ from ht.2)).trans (hge x ⟨t, ht'⟩)

/-- The trace constraint determines the fourth entry algebraically. -/
def rebuild (u v w : ℝ) : MovingFrame.Mat :=
  u • ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) +
  v • ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] ℝ)) +
  w • ((0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem rebuild_cont {u v w : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun x => rebuild (u x) (v x) (w x)) :=
  ((hu.smul continuous_const).add (hv.smul continuous_const)).add (hw.smul continuous_const)

theorem rebuild_x (u v w : ℝ) : rebuild u v w (1, 0) = (u, w) := by
  ext <;> simp [rebuild]

theorem rebuild_y (u v w : ℝ) : rebuild u v w (0, 1) = (v, -u) := by
  ext <;> simp [rebuild]

theorem rebuild_traceless (u v w : ℝ) : MovingFrame.traceless (rebuild u v w) := by
  simp [MovingFrame.traceless, rebuild_x, rebuild_y]

theorem rebuild_eq {M : MovingFrame.Mat} (h : MovingFrame.traceless M) :
    rebuild (M (1, 0)).1 (M (0, 1)).1 (M (1, 0)).2 = M := by
  have he : -(M (1, 0)).1 = (M (0, 1)).2 := by
    unfold MovingFrame.traceless at h
    linarith
  apply ContinuousLinearMap.ext
  intro z
  rw [FlowJacobian.vector_components (rebuild _ _ _) z, FlowJacobian.vector_components M z,
    rebuild_x, rebuild_y, he]

theorem rebuild_box {u v w d : ℝ} (hu : |u| ≤ d) (hv : |v| ≤ d) (hw : |w| ≤ d) :
    FirstStretch.Box (rebuild u v w) d := by
  constructor <;> simp only [Stretch.entries, rebuild_x, rebuild_y, abs_neg] <;> assumption

theorem rebuild_sub_box {u v w u' v' w' d : ℝ} (hu : |u - u'| ≤ d)
    (hv : |v - v'| ≤ d) (hw : |w - w'| ≤ d) :
    FirstStretch.Box (rebuild u v w - rebuild u' v' w') d := by
  have he (x : Point) :
      (rebuild u v w - rebuild u' v' w') x = rebuild u v w x - rebuild u' v' w' x := rfl
  constructor <;> simp only [Stretch.entries, he, Prod.fst_sub,
    Prod.snd_sub, rebuild_x, rebuild_y, neg_sub_neg, abs_sub_comm u' u] <;> assumption

/-- Causality holds even for pairs of unconstrained input paths. At any
time the output discrepancy is at most the largest entry discrepancy on
the past interval. -/
theorem matrix_projection_stable (ha : a ∈ Icc 0 T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (A : X → ℝ → MovingFrame.Mat)
    (hc : Continuous fun v : X × Icc (0 : ℝ) T => A v.1 v.2) :
    ∃ R : X → ℝ → MovingFrame.Mat, Continuous (fun v : X × Icc (0 : ℝ) T => R v.1 v.2) ∧
      (∀ x y b, b ∈ Icc 0 T → ∀ d, (∀ t ∈ Icc 0 b, FirstStretch.Box (A x t - A y t) d) →
        FirstStretch.Box (R x b - R y b) d) ∧
      ∀ x, ContinuousOn (R x) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, MovingFrame.traceless (R x t)) ∧
        (∀ t ∈ Icc 0 T, FirstStretch.Box (R x t) ρ) ∧
        (∀ s ∈ Icc a T, ∀ t ∈ Icc a T, FirstStretch.Box (R x s - R x t) (L * |s - t|)) ∧
        ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, MovingFrame.traceless (A x t)) →
          (∀ t ∈ Icc 0 b, FirstStretch.Box (A x t) ρ) →
          (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, FirstStretch.Box (A x s - A x t) (L * |s - t|)) →
          EqOn (R x) (A x) (Icc 0 b) := by
  obtain ⟨u, hu, hu', uprop⟩ := scalar_projection ha hρ hL (fun x t => (A x t (1, 0)).1)
    (hc.clm_apply continuous_const).fst
  obtain ⟨v, hv, hv', vprop⟩ := scalar_projection ha hρ hL (fun x t => (A x t (0, 1)).1)
    (hc.clm_apply continuous_const).fst
  obtain ⟨w, hw, hw', wprop⟩ := scalar_projection ha hρ hL (fun x t => (A x t (1, 0)).2)
    (hc.clm_apply continuous_const).snd
  let R : X → ℝ → MovingFrame.Mat := fun x t => rebuild (u x t) (v x t) (w x t)
  have hR : Continuous (fun z : X × Icc (0 : ℝ) T => R z.1 z.2) := rebuild_cont hu hv hw
  refine ⟨R, hR, ?_, ?_⟩
  · intro x y b hb d hd
    exact rebuild_sub_box
      (hu' x y b hb d fun t ht => (hd t ht).a)
      (hv' x y b hb d fun t ht => (hd t ht).b)
      (hw' x y b hb d fun t ht => (hd t ht).c)
  intro x
  obtain ⟨_, ub, ul, uf⟩ := uprop x
  obtain ⟨_, vb, vl, vf⟩ := vprop x
  obtain ⟨_, wb, wl, wf⟩ := wprop x
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr
    (hR.comp (continuous_const.prodMk continuous_id)), fun _ _ => rebuild_traceless _ _ _,
    fun t ht => rebuild_box (ub t ht) (vb t ht) (wb t ht), fun s hs t ht =>
      rebuild_sub_box (ul s hs t ht) (vl s hs t ht) (wl s hs t ht), ?_⟩
  intro b hb htr hB hD t ht
  have eu := uf b hb (fun s hs => (hB s hs).a) (fun s hs r hr => (hD s hs r hr).a) ht
  have ev := vf b hb (fun s hs => (hB s hs).b) (fun s hs r hr => (hD s hs r hr).b) ht
  have ew := wf b hb (fun s hs => (hB s hs).c) (fun s hs r hr => (hD s hs r hr).c) ht
  unfold R
  rw [eu, ev, ew]
  exact rebuild_eq (htr t ht)

/-- Moving-frame interface for the projection following equation `gc:observed`.
Every admissible prefix is left entirely unchanged. -/
theorem matrix_projection (ha : a ∈ Icc 0 T) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (A : X → ℝ → MovingFrame.Mat)
    (hc : Continuous fun v : X × Icc (0 : ℝ) T => A v.1 v.2) :
    ∃ R : X → ℝ → MovingFrame.Mat, Continuous (fun v : X × Icc (0 : ℝ) T => R v.1 v.2) ∧
      ∀ x, ContinuousOn (R x) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, MovingFrame.traceless (R x t)) ∧
        (∀ t ∈ Icc 0 T, FirstStretch.Box (R x t) ρ) ∧
        (∀ s ∈ Icc a T, ∀ t ∈ Icc a T, FirstStretch.Box (R x s - R x t) (L * |s - t|)) ∧
        ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, MovingFrame.traceless (A x t)) →
          (∀ t ∈ Icc 0 b, FirstStretch.Box (A x t) ρ) →
          (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, FirstStretch.Box (A x s - A x t) (L * |s - t|)) →
          EqOn (R x) (A x) (Icc 0 b) := by
  obtain ⟨R, hR, _, hp⟩ := matrix_projection_stable ha hρ hL A hc
  exact ⟨R, hR, hp⟩

end GsqgSingular.Causal
