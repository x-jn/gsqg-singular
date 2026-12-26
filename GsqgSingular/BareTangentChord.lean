/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentDirections
public import GsqgSingular.OldFlowPhysical
public import GsqgSingular.OldFlowHull

@[expose] public section

/-!
# Control of pairs of supporting trajectories

The mean spatial derivative on the moving straight segment drives the
exact difference of two trajectories. Its action backwards is bounded
by the same amplification as the forward action on the transverse dual.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open OldFlow (Selected CommonGrowth normE meanPath)
open MovingFrame (Mat traceless)

variable {T w R h κ : ℝ} {U : Velocity} {D : ℝ → Set Mat}
variable {S : Set Point} {g : ℝ → ℝ} {X Y : ℝ → Point}

theorem mean_continuous (hu : Family (fun s : Icc 0 T => U s))
    (hx : Trajectory T U X) (hy : Trajectory T U Y) :
    ContinuousOn (meanPath U X Y) (Icc 0 T) := by
  let F (s : Icc 0 T) (r : ℝ) := OldFlow.chord (U s) (X s) (Y s) r
  have hx' : Continuous (fun s : Icc 0 T => X s) :=
    continuousOn_iff_continuous_domRestrict.mp fun t ht => (hx t ht).continuousWithinAt
  have hy' : Continuous (fun s : Icc 0 T => Y s) :=
    continuousOn_iff_continuous_domRestrict.mp fun t ht => (hy t ht).continuousWithinAt
  have hF : Continuous (Function.uncurry F) := by
    have hs : Continuous (fun p : Icc 0 T × ℝ => AffineMap.lineMap (Y p.1) (X p.1) p.2) := by
      simp only [AffineMap.lineMap_apply_module']
      exact (continuous_snd.smul ((hx'.comp continuous_fst).sub
        (hy'.comp continuous_fst))).add (hy'.comp continuous_fst)
    exact hu.deriv.continuous.comp (continuous_fst.prodMk hs)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF 0 1).congr ?_
  intro s
  rw [intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- Only pairs at distance at most twice the near radius at the
observation time need a common lift. -/
def Chords (u : Regular T U) (S : Set Point) (D : ℝ → Set Mat)
    (g : ℝ → ℝ) (w h κ : ℝ) : Prop :=
  ∀ q : Icc 0 T, ∀ x ∈ transported u S q, ∀ y ∈ transported u S q,
    PV.radius (x-y) ≤ 2*((w/g q)*h) →
    ∀ p : Icc 0 T, ∀ z ∈ segment ℝ (flow u q p x) (flow u q p y),
      fderiv ℝ (U p) z ∈ D p ∧ traceless (fderiv ℝ (U p) z) ∧
      w/g p * ‖iteratedFDeriv ℝ 2 (U p) z‖ ≤ κ

theorem Chords.sample {u : Regular T U} (hc : Chords u S D g w h κ)
    (hg : ∀ t ∈ Icc 0 T, 0 < g t) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (q : Icc 0 T) (x : Point) (hx : x ∈ transported u S q) :
    fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x) := by
  have h₀ : PV.radius (x-x) ≤ 2*((w/g q)*h) := by
    have := hg _ q.property
    rw [sub_self, show PV.radius 0 = 0 by simp [PV.radius, PV.sqLen]]
    positivity
  have hx' := hc q x hx x hx h₀ q _ (left_mem_segment ℝ _ _)
  rw [flow_identity] at hx'
  exact ⟨OldFlow.mem_hull hx'.1, hx'.2.1⟩

theorem backward_chord (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hc : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hR : 0 ≤ R) (hw : 0 ≤ w)
    (hx : Trajectory T U X) (hy : Trajectory T U Y)
    (hD : ∀ p : Icc 0 T, ∀ z ∈ segment ℝ (X p) (Y p),
      fderiv ℝ (U p) z ∈ D p ∧ traceless (fderiv ℝ (U p) z))
    (q p : Icc 0 T) (hpq : p ≤ q) (hr : PV.radius (X q - Y q) ≤ w/g q) :
    PV.radius (X p - Y p) ≤ R * (w/g p) := by
  let P (s : ℝ) := segment ℝ (X s) (Y s)
  have hP (s) (_ : s ∈ Icc 0 T) : Convex ℝ (P s) := convex_segment _ _
  have hX (s) (_ : s ∈ Icc 0 T) : X s ∈ P s := left_mem_segment ℝ _ _
  have hY (s) (_ : s ∈ Icc 0 T) : Y s ∈ P s := right_mem_segment ℝ _ _
  have hU (s) (hs : s ∈ Icc 0 T) : ContinuousOn (fderiv ℝ (U s)) (P s) :=
    (hu.deriv.slice ⟨s,hs⟩).continuous.continuousOn
  have hpath := OldFlow.difference_path hP hX hY hU
    (fun s hs x _ => u.differentiable s hs x)
    (OldFlow.trajectory_ac u hx) (OldFlow.trajectory_ac u hy)
    (OldFlow.trajectory_ae hx Subset.rfl) (OldFlow.trajectory_ae hy Subset.rfl)
  have hsel : Selected D 0 T (meanPath U X Y) := by
    refine Eventually.of_forall fun s hs => ?_
    exact OldFlow.average_mem (hP s hs) (hX s hs) (hY s hs) (hU s hs)
      fun z hz => (hD ⟨s,hs⟩ z hz).1
  have hsub : Icc p.val q.val ⊆ Icc 0 T := Icc_subset_Icc p.property.1 q.property.2
  have ht : ∀ᵐ s, s ∈ Icc p.val q.val → traceless (meanPath U X Y s) := by
    refine Eventually.of_forall fun s hs => ?_
    have hs' := hsub hs
    have hm : meanPath U X Y s ∈ OldFlow.hull (fderiv ℝ (U s) '' P s) :=
      OldFlow.average_mem (hP s hs') (hX s hs') (hY s hs') (hU s hs')
        (fun _ hz => mem_image_of_mem _ hz)
    refine OldFlow.hull_traceless hm ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (hD ⟨s,hs'⟩ z hz).2
  have hi : IntervalIntegrable (meanPath U X Y) volume p q :=
    ((mean_continuous hu hx hy).mono hsub).intervalIntegrable_of_Icc hpq
  exact polar_outer ⟨_,hsel⟩ p.property (hg _ p.property) hw hR
    (polar_transport hc p.property ⟨hpq,q.property.2⟩ hg hsel hi ht
      (hpath.restrict p.property q.property) (polar_inner hc q.property hg hw hr))

end GsqgSingular.BareTangent
