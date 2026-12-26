/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelConvergence
public import GsqgSingular.GraphLevelPeriodic
public import GsqgSingular.LateProfileFamily
public import GsqgSingular.LateProfileScales

@[expose] public section

/-!
# Uniform spatial graph convergence at fixed scales

The sample time may depend on both the parameter and a compact
clock variable. At a fixed scale the packet uses a fixed central
cell. The periodic background needs only one period. Interpolating
on the label bands then pays one spatial derivative.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped Topology
namespace GsqgSingular.LateProfile.Plane
open GraphLevel (Event bands slice)
open GraphLevel.Estimates (Bounded domain rescale)

variable {X Y : Type*} [TopologicalSpace X]
    {e P R B C r L : ℝ} {m : ℕ}
    {u : X × Y → Event → ℝ} {t : X × Y → ℝ} {lam : X × Y → ℝ → ℝ}

def UniformAt (e : ℝ) (m : ℕ) (f : X × Y → Field) : Prop :=
  ∀ x : X, ∀ d : ℝ, 0 < d → ∀ᶠ w in 𝓝 x,
    ∀ y : Y, Bounded (domain e) m d (f (w,y) - f (x,y))

theorem interpolate_uniform (he : 0 < e) (hB : 0 ≤ B) {f : X × Y → Field}
    (hf : ∀ z, Bounded (domain e) (m+1) B (f z))
    (h₀ : ∀ x : X, ∀ d : ℝ, 0 < d → ∀ᶠ w in 𝓝 x,
      ∀ y : Y, ∀ z ∈ domain e, ‖f (w,y) z - f (x,y) z‖ ≤ d) :
    UniformAt e m f := by
  intro x d hd
  let F (z : X × Y) := f z - f (x,z.2)
  let L := comap (Prod.fst : X × Y → X) (𝓝 x)
  have hq : ∀ δ : ℝ, 0 < δ → ∀ᶠ z in L, ∀ p ∈ domain e, ‖F z p‖ ≤ δ := by
    intro δ hδ
    apply eventually_comap.mpr
    filter_upwards [h₀ x δ hδ] with w hw
    rintro ⟨w',y⟩ rfl
    exact hw y
  have hh := Bounded.tendsto_zero (f := F) he (add_nonneg hB hB)
    (fun z => (hf z).sub (hf (x,z.2)) he) hq d hd
  filter_upwards [eventually_comap.mp hh] with w hw
  exact fun y => hw (w,y) rfl

variable [TopologicalSpace Y] [CompactSpace Y]

theorem sample_compact
    (h : Samples e lam t u)
    (hc : Continuous fun z => lam z (t z)) (hp : ∀ z, 0 < lam z (t z))
    (R : ℝ) (x : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ w in 𝓝 x, ∀ y : Y, ∀ z ∈ domain e, |z.1| ≤ R →
      ‖slice (u (w,y)) (t (w,y)) z - slice (u (x,y)) (t (x,y)) z‖ ≤ d := by
  let _ : CompactSpace (bands e) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  let V := Y × Icc (-R) R × bands e
  let p : X × V → X × Y := fun z => (z.1,z.2.1)
  have h₁ : Continuous p := continuous_fst.prodMk continuous_snd.fst
  let v : X × V → Point := fun z =>
    (z.2.2.1.val / lam (p z) (t (p z)),0)
  have h₂ : Continuous v := (continuous_snd.snd.fst.subtypeVal.div
    (hc.comp h₁) (fun z => (hp (p z)).ne')).prodMk continuous_const
  let A : C(X × V,ℝ) := ⟨_,(show Continuous fun a : ((X × Y) × Point) × bands e =>
      u a.1.1 ((t a.1.1,lam a.1.1 (t a.1.1)*a.1.2.1),a.2.val) from h).comp
    ((h₁.prodMk h₂).prodMk continuous_snd.snd.snd)⟩
  have h₃ : ∀ᶠ w in 𝓝 x, dist (A.curry w) (A.curry x) < d :=
    (Metric.continuousAt_iff' (f := fun w => A.curry w) (b := x)).mp
      A.curry.continuous.continuousAt d hd
  filter_upwards [h₃] with w hw
  intro y z hz hr
  let j : V := (y,⟨z.1,abs_le.mp hr⟩,⟨z.2,hz.2⟩)
  have hj (w : X) : A.curry w j = slice (u (w,y)) (t (w,y)) z := by
    change u (w,y) ((t (w,y),lam (w,y) (t (w,y)) *
      (z.1 / lam (w,y) (t (w,y)))),z.2) = _
    simp only [mul_div_cancel₀ _ (hp (w,y)).ne',slice]
  have hh := (ContinuousMap.dist_apply_le_dist (f := A.curry w) (g := A.curry x) j).trans hw.le
  rwa [hj w,hj x,dist_eq_norm] at hh

theorem sample_periodic
    (h : Samples e lam t u)
    (hc : Continuous fun z => lam z (t z)) (hp : ∀ z, 0 < lam z (t z))
    (hP : 0 < P) (hper : ∀ z, ∀ b ∈ bands e,
      Function.Periodic (fun x => u z ((t z,x),b)) P)
    (x : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ w in 𝓝 x, ∀ y : Y, ∀ z ∈ domain e,
      ‖slice (u (w,y)) (t (w,y)) z - slice (u (x,y)) (t (x,y)) z‖ ≤ d := by
  filter_upwards [sample_compact h hc hp (P/2) x d hd] with w hw
  rintro y ⟨v,b⟩ hz
  have hh (a : X) : slice (u (a,y)) (t (a,y)) (v,b) =
      slice (u (a,y)) (t (a,y)) (GraphLevel.center hP v,b) := by
    obtain ⟨j,hj⟩ := GraphLevel.center_translates hP v
    have h' := (hper (a,y) b hz.2).zsmul j (v - j • P)
    rw [sub_add_cancel,hj] at h'
    exact h'
  rw [hh w,hh x]
  exact hw y _ ⟨trivial,hz.2⟩ (GraphLevel.abs_center hP v)

theorem sample_jets {b : X × Y → Event → ℝ}
    (he : 0 < e) (hL : 0 < L) (hB : 0 ≤ B)
    (hu : Samples e lam t u) (hb : Samples e lam t b)
    (hc : Continuous fun z => lam z (t z)) (hl : ∀ z, L ≤ lam z (t z))
    (hP : 0 < P) (hper : ∀ z, ∀ y ∈ bands e,
      Function.Periodic (fun x => b z ((t z,x),y)) P)
    (hf : ∀ z, Bounded (domain e) (m+1) B
      (rescale (copy R (u z) (b z)) (t z) (lam z (t z)))) :
    UniformAt e m (fun z => slice (copy R (u z) (b z)) (t z)) := by
  have hp (z) := hL.trans_le (hl z)
  have h₁ : 1 ≤ max 1 L⁻¹ := le_max_left _ _
  have h₂ : 0 ≤ max 1 L⁻¹ := zero_le_one.trans h₁
  refine interpolate_uniform he
    (mul_nonneg hB (pow_nonneg h₂ (m+1))) (fun z => ?_) ?_
  · have h₃ : |(lam z (t z))⁻¹| ≤ max 1 L⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (hp z))]
      exact (inv_anti₀ hL (hl z)).trans (le_max_right _ _)
    refine (stretch_bound he h₁ h₃ hB (hf z)).congr ?_
    intro p _
    simp only [rescale,slice,mul_inv_cancel_left₀ (hp z).ne']
  · intro x d hd
    filter_upwards [sample_compact hu hc hp R x d hd,
      sample_periodic hb hc hp hP hper x d hd] with w hw h'
    intro y z hz
    by_cases h : |z.1| ≤ R
    · simpa only [slice,copy,ite_eq_left h] using hw y z hz h
    · simpa only [slice,copy,ite_eq_right h] using h' y z hz

end GsqgSingular.LateProfile.Plane
