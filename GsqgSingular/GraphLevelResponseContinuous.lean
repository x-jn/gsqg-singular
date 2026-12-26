/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponsePointwise
public import GsqgSingular.GraphLevelResponseInitial
public import GsqgSingular.FirstProfileContinuous

@[expose] public section

/-!
# Joint continuity of a parameterized first strip
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Real
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {μ : Measure ℝ} {W : Weights (J S)} {m N : ℕ}
    {X : Type*} [TopologicalSpace X] {hN : 0 < N}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem column_joint (h : 0 ≤ S) {u : X → Strip W μ ε m} (hu : Continuous u)
    {t : X → J S} (ht : Continuous t) {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (he : ∀ a, y a ∈ bands ε) :
    Continuous (fun a => column h (u a) 0 ((t a,x a),y a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  let p := fun b => (((t b).val,x b),y b)
  let f := fun b => column h (u b) 0 (p b)
  let g := fun b => column h (u a) 0 (p b)
  have hg : Continuous g := (column_continuous h (u a) 0).comp_continuous
    (((continuous_subtypeVal.comp ht).prodMk hx).prodMk hy)
    (fun b => ⟨⟨(t b).property,trivial⟩,bands_eq_domain ε ▸ he b⟩)
  have hd : Tendsto (fun b => f b - g b) (𝓝 a) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun b => W.w (t b) * ‖u b - u a‖) ?_ ?_
    · refine Eventually.of_forall fun b => ?_
      have heq := column_add h (u b - u a) (u a) (t b) (x b)
        ⟨y b,bands_eq_domain ε ▸ he b⟩
      rw [sub_add_cancel] at heq
      have hfg : f b - g b = column h (u b - u a) 0 (p b) := sub_eq_iff_eq_add.mpr heq
      rw [hfg]
      exact column_bound h _ (t b) _ _ _
    · have hc : Continuous (fun b => W.w (t b) * ‖u b - u a‖) :=
        (W.w.continuous.comp ht).mul (hu.sub continuous_const).norm
      simpa only [sub_self,norm_zero,mul_zero] using hc.tendsto a
  have hlim := hd.add (hg.tendsto a)
  simpa only [sub_add_cancel,zero_add] using! hlim


/-- Joint continuity gives the uniform-in-space topology used for the
matrix and the initial scalar, by periodicity in the horizontal coordinate. -/
theorem uniform_graph (h : 0 ≤ S) {u : X → Strip W (Mixed.first N hN) ε m}
    (hu : Continuous u) :
    FirstProfile.UniformGraph ε S (fun a => shifted S (column h (u a) 0)) := by
  let Q := 2*π*N
  have hQ : 0 < Q := by unfold Q; positivity
  refine FirstProfile.uniformGraph hQ ?_ ?_
  · intro i s _ y _ x
    change column h (u i) 0 ((s+S,x+Q),y) = column h (u i) 0 ((s+S,x),y)
    unfold Q
    simp only [column,synth_first_periodic hN (coeff (u i)) x]
  · let A := (X × J S) × (Icc (-(Q/2)) (Q/2) × bands ε)
    have hc := column_joint h
      (u := fun z : A => u z.1.1) (hu.comp continuous_fst.fst)
      (t := fun z => z.1.2) continuous_fst.snd
      (x := fun z => z.2.1.val) (y := fun z => z.2.2.val)
      (continuous_subtypeVal.comp continuous_snd.fst)
      (continuous_subtypeVal.comp continuous_snd.snd) (fun z => z.2.2.property)
    simpa only [shifted_point] using hc

/-- Uniform bounds of every order at the initial end of the strip. -/
theorem initial_bounds (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    {l : ℝ} (hl : 0 < l) (u : Strip W (Mixed.first N hN) ε m) (B : ℕ → ℝ)
    (hjet : ∀ i : ℕ, ∃ g : ℤ → Jet (domain ε) (i+1),
      InitialJet h u (i+1) g ∧ Summable (startWeight N (i+1) g) ∧
        ∑' j, startWeight N (i+1) g j ≤ B i) :
    ∀ i : ℕ, Estimates.Bounded (Estimates.domain ε) (i+1)
      ((2*(1+l))^(i+1) * B i) (Estimates.rescale (shifted S (column h u 0)) (-S) l) := by
  intro i
  obtain ⟨g,hg,hs,hb⟩ := hjet i
  exact hg.bound he he' hl hs hb

theorem fifth (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 5 ≤ m)
    {l B : ℝ} (hω : ∀ t, W.ω t = l)
    (u : Strip W μ ε m) (hb : ∀ t, W.w t * ‖u‖ ≤ B) :
    ∀ s ∈ Icc (-S) 0, Estimates.Bounded (Estimates.domain ε) 5 (2^m * B)
      (Estimates.rescale (shifted S (column h u 0)) s l) := by
  intro s hs
  have hd := (shifted_bound h he he' u hs).truncate hm
  rw [hω] at hd
  exact hd.enlarge (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb _) (by positivity))

end GsqgSingular.GraphLevel.ErrorMode.Time
