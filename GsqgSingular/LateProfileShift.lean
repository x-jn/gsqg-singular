/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTrack

@[expose] public section

/-!
# The late interval in the gluing clock

Shifting [a,T] to [0,T−a] preserves the one-sided time derivatives,
including the derivative at the joining point. No data to the left of
the joining point are required.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates
open GlobalEnergy (shifted)
open EarlyProfile (CJets Spatial spatial_iff)
open UniformDecay (time)
open BareGlue (Track spatial_mono)

variable {a T e B P r t : ℝ} {m : ℕ}
  {lam φ χ : ℝ → ℝ} {Z b : Event → ℝ} {W : Path}

def rate (a T : ℝ) (W : Path) : Path :=
  fun t z => derivWithin (fun s => W s z) (Icc a T) t

theorem late_mem (a T : ℝ) : MapsTo (fun s => s+a) (Icc 0 (T-a)) (Icc a T) :=
  fun _ h => ⟨le_add_of_nonneg_left h.1,(add_le_add h.2 le_rfl).trans_eq (sub_add_cancel _ _)⟩

theorem shifted_spatial (h : CJets m (fun t : Icc a T => W t)) :
    Spatial (T-a) m (shifted a W) := by
  let f (t : Icc 0 (T-a)) : Icc a T := ⟨t.val+a,late_mem a T t.property⟩
  have hf : Continuous f := (continuous_subtypeVal.add continuous_const).subtype_mk _
  exact spatial_iff.mpr (h.reindex hf)

theorem shifted_track (h : Band.Bump e φ)
    (A : Admissible e (Icc a T) (signedDensity φ) Z)
    (ha : a < T) (hl : ContDiffOn ℝ 1 lam (Icc a T))
    (hc : ContinuousOn χ (Icc a T))
    (hl' : ∀ t ∈ Icc a T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc a T) t)
    (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc a T, Bounded (domain e) (m+3) B (rescale Z t (lam t)))
    {D : ℝ} (hD : 0 ≤ D)
    (hft : ∀ t ∈ Icc a T, Bounded (domain e) (m+1) D (graphDot e (Icc a T) Z t (lam t))) :
    let U := scalarPath (signedDensity φ) lam Z
    Spatial (T-a) (m+2) (shifted a U) ∧
      Track (T-a) m (shifted a U) (shifted a (rate a T U)) := by
  intro U
  have hi := uniqueDiffOn_Icc ha
  obtain ⟨hu,hv⟩ := time_jets h A hi hl hc hl' hB hf hD hft
  have hs := shifted_spatial (W := U) hu
  refine ⟨hs,spatial_mono hs (Nat.le_succ _),shifted_spatial (W := rate a T U) hv,?_⟩
  intro s ht x
  have hr : HasDerivWithinAt (fun r => r+a) 1 (Icc 0 (T-a)) s :=
    ((hasDerivAt_id' s).add_const a).hasDerivWithinAt
  have hd := (scalar_deriv A hi hl (late_mem a T ht) x).differentiableWithinAt.hasDerivWithinAt
  exact (hd.comp s hr (late_mem a T)).congr_deriv (mul_one _)

theorem shifted_material {α d ν : ℝ} {V : Point → Point}
    (h : Track (T-a) m (shifted a W) (shifted a (rate a T W)))
    (ha : a < T) (ht : t ∈ Icc 0 (T-a)) :
    BareGlue.material α d ν V (shifted a W t) (time (T-a) (shifted a W) t) =
      defect (Icc a T) ν V (EarlyKernel.Kd α d (W (t+a))) W (t+a) := by
  rw [h.actual (sub_pos.mpr ha) ht]
  rfl

theorem shifted_pair (h : Band.Bump e φ)
    (A : Admissible e (Icc a T) (signedDensity φ) Z)
    (Ab : Admissible e (Icc a T) (signedDensity φ) b)
    (ho : Overlap e (Icc a T) r P Z b) (hr : r < P)
    (ha : a < T) (hl : ContDiffOn ℝ 1 lam (Icc a T))
    (hc : ContinuousOn χ (Icc a T))
    (hl' : ∀ t ∈ Icc a T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc a T) t)
    (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc a T, Bounded (domain e) (m+3) B (rescale Z t (lam t)))
    (hb : ∀ t ∈ Icc a T, Bounded (domain e) (m+3) B (rescale b t (lam t)))
    {D : ℝ} (hD : 0 ≤ D)
    (hft : ∀ t ∈ Icc a T, Bounded (domain e) (m+1) D (graphDot e (Icc a T) Z t (lam t)))
    (hbt : ∀ t ∈ Icc a T, Bounded (domain e) (m+1) D (graphDot e (Icc a T) b t (lam t))) :
    let U := scalarPath (signedDensity φ) lam (copy P Z b)
    let U₀ := scalarPath (signedDensity φ) lam b
    let L := shifted a U
    let L₀ := shifted a U₀
    Spatial (T-a) (m+2) L ∧ Spatial (T-a) (m+2) L₀ ∧
      Track (T-a) m L (shifted a (rate a T U)) ∧
      Track (T-a) m L₀ (shifted a (rate a T U₀)) ∧
      Track (T-a) m (L-L₀) (time (T-a) (L-L₀)) ∧
      L 0 = U a ∧ L (T-a) = U T := by
  intro U U₀ L L₀
  obtain ⟨h₁,h₂⟩ := shifted_track h (admissible ho hr A Ab) ha hl hc hl' hB
    (fun t ht => rescaled_bound ho hr ht (hf t ht) (hb t ht)) hD
    (fun t ht => dot_bound ho hr ht (hft t ht) (hbt t ht))
  obtain ⟨h₃,h₄⟩ := shifted_track h Ab ha hl hc hl' hB hb hD hbt
  exact ⟨h₁,h₃,h₂,h₄,(h₂.sub h₄).with_time (sub_pos.mpr ha),
    congrArg U (zero_add a),congrArg U (sub_add_cancel T a)⟩

end GsqgSingular.LateProfile.Plane
