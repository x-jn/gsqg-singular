/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRegular
public import GsqgSingular.LateProfileRow
public import GsqgSingular.LateProfilePlane

@[expose] public section

/-!
# Joint regularity of the two physical profiles

The spatial constant is chosen before the cutoff scale, the finite
row and the time interval. The bounds needed only for continuity
of time derivatives are allowed to depend on that row.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Set
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped LateGraph LateIteration
open EarlyProfile (CJets)
open GraphLevel (Event bands signedDensity scalarPath normalized)
open GraphLevel.Estimates (Bounded domain rescale)

variable {e : ℝ} {φ : ℝ → ℝ}

def UniformSlices (I : Set ℝ) (C : ℝ) (W : Path) : Prop :=
  CJets 12 (fun t : I => W t) ∧
  CJets 10 (fun t : I => fun z => derivWithin (fun s => W s z) I t.val) ∧
  ∀ t ∈ I, (∀ z, W t z ∈ Icc (0:ℝ) 1) ∧ Function.Even (W t) ∧
    (∀ z, |z.2| ≤ 86/100 → W t z = 1) ∧ (∀ z, 114/100 ≤ |z.2| → W t z = 0) ∧
    (∀ k ≤ 12, ∀ z, ‖iteratedFDeriv ℝ k (W t) z‖ ≤ C) ∧
    ∀ z, HasDerivWithinAt (fun s => W s z)
      (derivWithin (fun s => W s z) I t) I t

theorem uniform_slice (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {Z : Event → ℝ} {lam χ : ℝ → ℝ} {D : ℝ},
      GraphLevel.Admissible e I (signedDensity φ) Z → UniqueDiffOn ℝ I →
      ContDiffOn ℝ 1 lam I → ContinuousOn χ I →
      (∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t) →
      (∀ t ∈ I, Thin e Z t) →
      (∀ t ∈ I, ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) →
      (∀ t ∈ I, Bounded (domain e) 13 1 (rescale Z t (lam t))) →
      0 ≤ D → (∀ t ∈ I, Bounded (domain e) 11 D (graphDot e I Z t (lam t))) →
      UniformSlices I C (scalarPath (signedDensity φ) lam Z) := by
  obtain ⟨C,hC,hk⟩ := GraphLevel.spatial_estimate h he he' 12 zero_le_one
  refine ⟨C,hC,?_⟩
  intro I Z lam χ D A hi hl hc hl' hz ho hf hD ht'
  obtain ⟨h₁,h₂⟩ := time_jets (m := 10) h A hi hl hc hl' zero_le_one hf hD ht'
  refine ⟨h₁,h₂,fun t ht => ?_⟩
  obtain ⟨hu,hv,hw,hx⟩ := shape_of_profile (lam := lam) A (normalized h he') hi ht
    (hz t ht) (ho t ht)
  exact ⟨hu,hv,hw,hx,fun k hj =>
    (hk I Z lam t A ht (hf t ht)).2 k (hj.trans (by decide : 12 ≤ 12+1)),
    fun z => (scalar_deriv A hi hl ht z).differentiableWithinAt.hasDerivWithinAt⟩

theorem regular_pair (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {P : Moving} {G : Grid} {K a T L A p ρ : ℝ} {lam χ ν : ℝ → ℝ}
        {b : Event → ℝ} (r : Row P G K (VerticalJet.domain e) 14),
      let I := Icc a T
      let σ := TimeChange.clock T ν
      let Z := Primitive.graph b (sheet σ r.u)
      a < T → TimeChange.Change a T ν → ContinuousOn ν I →
      MapsTo σ I (Icc P.a 0) → 1 ≤ L → (∀ t ∈ I, 0 < lam t ∧ |lam t| ≤ L) →
      ContDiffOn ℝ 1 lam I → ContinuousOn χ I →
      (∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t) →
      GraphLevel.Admissible e I (signedDensity φ) b →
      (∀ t ∈ I, Thin e b t) →
      (∀ t ∈ I, ∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y)) →
      (∀ t ∈ I, Bounded (domain e) 13 1 (rescale b t (lam t))) →
      (∀ t ∈ I, Bounded (domain e) 11 A (graphDot e I b t (lam t))) →
      Parity 1 r.u → r.Derivatives →
      (∀ t ∈ I, Bounded (domain e) 14 (1/32) (rescale Z t (lam t))) →
      Plane.Overlap e I ρ p Z b → ρ < p →
      UniformSlices I C (scalarPath (signedDensity φ) lam (Plane.copy p Z b)) ∧
      UniformSlices I C (scalarPath (signedDensity φ) lam b) := by
  obtain ⟨C,hC,H⟩ := uniform_slice h he he'
  refine ⟨C,hC,?_⟩
  intro P G K a T L A p ρ lam χ ν b r I σ Z ha hn hv hs hL hfreq hl hc hl'
    hb ht ho hf ht' hp hd hz hO hρ
  obtain ⟨hZ,B,hB,hR⟩ := physical_regularity (n := 13) (k := 11)
    (u := r.u) (v := r.v) ha hn hv hs hL hfreq h hb ht' (by decide) (by decide)
    hd.1 (hd.evolves (by decide : 11+1 ≤ 14)).2 (le_refl 1) hz
  have hi := uniqueDiffOn_Icc ha
  have hodd (t : ℝ) (ht : t ∈ I) : ∀ x, ∀ y ∈ bands e,
      Z ((t,-x),-y) = -Z ((t,x),y) :=
    Primitive.reflected_graph (reflect σ hp (hs ht)) (ho t ht)
  have hM := hB.trans (le_max_left B A)
  have hD (t : ℝ) (h : t ∈ I) := (ht' t h).enlarge (le_max_right B A)
  exact ⟨H (Plane.admissible hO hρ hZ hb) hi hl hc hl'
      (fun t h => Plane.thin p (hR t h).1 (ht t h))
      (fun t h => Plane.odd p (hodd t h) (ho t h))
      (fun t h => Plane.rescaled_bound hO hρ h (hR t h).2.1 (hf t h))
      hM (fun t h => Plane.dot_bound hO hρ h
        ((hR t h).2.2.enlarge (le_max_left B A)) (hD t h)),
    H hb hi hl hc hl' ht ho hf hM hD⟩

end GsqgSingular.LateProfile.Lattice
