/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileAssembly

@[expose] public section

/-!
# Joint physical regularity on a closed late slab

The graph and its time derivative are measured at fixed horizontal
phase. The Eulerian derivative of the profile includes the extra
horizontal transport from the change of phase. The spatial constants
do not depend on the time-derivative budget or on the slab length.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates
open EarlyProfile (Spatial)
open UniformDecay (time)

variable {e B S P r L R : ℝ} {m : ℕ} {φ lam χ : ℝ → ℝ}
    {Z b : Event → ℝ}

theorem difference_estimate (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (m : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {I : Set ℝ} {Z b : Event → ℝ} {lam : ℝ → ℝ} {t P r : ℝ},
        Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
        Overlap e I r P Z b → r < P → t ∈ I →
        Bounded (domain e) (m+1) B (rescale Z t (lam t)) →
        Bounded (domain e) (m+1) B (rescale b t (lam t)) →
        let W := scalarPath (signedDensity φ) lam (copy P Z b)
        let Wb := scalarPath (signedDensity φ) lam b
        ContDiff ℝ (m+1 : ℕ) (W t - Wb t) ∧
          ∀ j ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ j (W t - Wb t) x‖ ≤ C := by
  obtain ⟨C,hC,hreg⟩ := spatial_estimate h he he' m hB
  refine ⟨C+C,add_nonneg hC hC,?_⟩
  intro I Z b lam t P r A Ab ho hr ht hZ hb W Wb
  obtain ⟨hf,hf'⟩ := hreg I (copy P Z b) lam t (admissible ho hr A Ab) ht
    (rescaled_bound ho hr ht hZ hb)
  obtain ⟨hg,hg'⟩ := hreg I b lam t Ab ht hb
  refine ⟨hf.sub hg,fun j hj x => ?_⟩
  have hj' : (j : ℕ∞ω) ≤ ↑(m+1 : ℕ) := by exact_mod_cast hj
  rw [iteratedFDeriv_sub_apply (hf.of_le hj').contDiffAt (hg.of_le hj').contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hf' j hj x) (hg' j hj x))

/-- The raw spatial and time regularity on both sides of the same
cut. No derivative of the sharp single-copy selector is taken. -/
theorem slab (h : Band.Bump e φ)
    (A : Admissible e (Icc 0 S) (signedDensity φ) Z)
    (Ab : Admissible e (Icc 0 S) (signedDensity φ) b)
    (ho : Overlap e (Icc 0 S) r P Z b) (hr : r < P)
    (hS : 0 < S) (hl : ContDiffOn ℝ 1 lam (Icc 0 S))
    (hc : ContinuousOn χ (Icc 0 S))
    (hl' : ∀ t ∈ Icc 0 S, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 S) t)
    (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+3) B (rescale Z t (lam t)))
    (hb : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+3) B (rescale b t (lam t)))
    {D : ℝ} (hD : 0 ≤ D)
    (hft : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+1) D (graphDot e (Icc 0 S) Z t (lam t)))
    (hbt : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+1) D (graphDot e (Icc 0 S) b t (lam t))) :
    let W := scalarPath (signedDensity φ) lam (copy P Z b)
    let Wb := scalarPath (signedDensity φ) lam b
    (Spatial S (m+2) W ∧ Spatial S m (time S W) ∧
      ∀ t ∈ Icc 0 S, ∀ z, HasDerivWithinAt (fun s => W s z) (time S W t z) (Icc 0 S) t) ∧
    (Spatial S (m+2) Wb ∧ Spatial S m (time S Wb) ∧
      ∀ t ∈ Icc 0 S, ∀ z, HasDerivWithinAt (fun s => Wb s z) (time S Wb t z) (Icc 0 S) t) :=
  ⟨LateProfile.spatial h (admissible ho hr A Ab) hS hl hc hl' hB
      (fun t ht => rescaled_bound ho hr ht (hf t ht) (hb t ht)) hD
      (fun t ht => dot_bound ho hr ht (hft t ht) (hbt t ht)),
    LateProfile.spatial h Ab hS hl hc hl' hB hb hD hbt⟩

theorem join (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (m : ℕ) (hB : 0 ≤ B) :
    ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
    ∀ {I : Set ℝ} {Z b : Event → ℝ} {lam : ℝ → ℝ} {t P r L R d : ℝ},
      Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
      Overlap e I r P Z b → r < P → UniqueDiffOn ℝ I → t ∈ I →
      0 < L → L ≤ lam t → r < L * R →
      Thin e Z t → Thin e b t →
      (∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) →
      (∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y)) →
      Bounded (domain e) (m+1) B (rescale Z t (lam t)) →
      Bounded (domain e) (m+1) B (rescale b t (lam t)) →
      0 ≤ d → Bounded (domain e) m d (rescale Z t (lam t) - rescale b t (lam t)) →
      let g := scalarPath (signedDensity φ) lam (copy P Z b) t
      let Wb := scalarPath (signedDensity φ) lam b t
      let u := g - Wb
      ContDiff ℝ (m+1:ℕ) g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ G) ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ Function.Even g ∧
      (∀ x, |x.2| ≤ 86/100 → g x = 1) ∧ (∀ x, 114/100 ≤ |x.2| → g x = 0) ∧
      (∀ x, R < |x.1| → g x = Wb x) ∧ tsupport u ⊆ Icc (-R,-2) (R,2) ∧
      ContDiff ℝ m u ∧ (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C*d) ∧
      0 ≤ C*d ∧ GlobalEnergy.SupBound 1 m u (C*d) := by
  obtain ⟨C,G,hC,hG,hjoin⟩ := joining_trace h he he' m hB
  refine ⟨C,G,hC,hG,?_⟩
  intro I Z b lam t P r L R d A Ab ho hr hi ht hL hl hR hZ hb hz hb' hf hg hd hfg
  exact hjoin (lam := lam) (lam' := lam) (admissible ho hr A Ab) hi ht Ab ht
    (thin P hZ hb) hb (odd P hz hb') (rescaled_bound ho hr ht hf hg) hg hd
    (difference_bound ho hr ht hd hfg)
    (fun X hx => from_packet hL hl hR (outside ho ht) X hx.le)

end GsqgSingular.LateProfile.Plane
