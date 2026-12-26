module

public import GsqgSingular.PropagatorWaveJets
public import GsqgSingular.HyperplanePrincipal

@[expose] public section

/-! # Lifting the reference line and the homogeneous evolution -/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal.VerticalJet
open Band (Scales density both)
open Hyperplane (FullGraph Graph Schedule graphMap graphOperator graphOperator_ae
  atFrequency Window)

variable {α ε a t R k h d : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem lift_eigen {Y : Graph (density φ)} {g : Jet (domain ε) M}
    (he : atFrequency σ w.bump.profile k 0 Y = h • Y)
    (hg : w.embed M g = graphMap σ w.bump.profile Y) :
    w.graphMatrix M (k,0) g = h • g := by
  apply w.embed_injective M
  change w.embed M (w.generatorCLM M k 0 g) = _
  rw [w.embed_generator σ,w.embed_real,hg]
  apply Lp.ext
  filter_upwards [w.eigen_equation σ he,
    graphOperator_ae σ w.bump.profile k 0 (graphMap σ w.bump.profile Y),
    Lp.coeFn_smul h (graphMap σ w.bump.profile Y)] with z hz hu hv
  have hf := hz.2
  rw [Pi.zero_apply,sub_eq_zero] at hf
  rw [hu.2,hv,Pi.smul_apply,Complex.real_smul,hf]

include σ in
theorem homogeneous_lift (S : Schedule a t d) (hk : 0 ≤ k) (hat : a ≤ t)
    {X : ℝ → FullGraph (density φ)} {x : Jet (domain ε) M}
    (hx : w.embed M x = X a) (hX : S.GraphSolution (α-1) k 0 a (X a) X) :
    ∃ Y, Solves (w.jetField S M k) 0 a t a x Y ∧
      ∀ r ∈ Icc a t, w.embed M (Y r) = X r := by
  have hN : IntervalIntegrable (0 : ℝ → Jet (domain ε) M) volume a t := intervalIntegrable_const
  obtain ⟨Y,hY,_,hu⟩ := w.jet_ivp σ S hk hN (left_mem_Icc.mpr hat) x
  have hn : (fun _ : ℝ => w.embed M (0 : Jet (domain ε) M)) = 0 := by
    funext r
    exact map_zero _
  have hf : jetForcing S k (0 : ℝ → Jet (domain ε) M) = 0 := by
    funext r
    simp [jetForcing]
  rw [hf] at hY
  exact ⟨Y,hY,fun _ hr => hu X (by simp only [Pi.zero_apply,hn,hx]; exact hX) hr⟩

private theorem normal_restrict (S : Schedule a t d) (hk : 0 ≤ k)
    (Y : Graph (density φ)) {u : ℝ} (hu : u ≤ t) (he : u = t) :
    (S.restrict le_rfl hu).normalGraph σ w.bump.profile hk Y =
      S.normalGraph σ w.bump.profile hk Y := by
  subst u
  rfl

theorem normalPath_eq {l μ η r₀ e L : ℝ} {S : Schedule a t d}
    {P : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    (v : Window (density φ) (α-1) R L μ l k η r₀ e S P Y)
    (he : l*μ ≤ Band.sigma (density φ) (α-1) (l*k) 0) :
    v.normalPath σ w.bump.profile = S.normalGraph σ w.bump.profile v.freq.1.le Y :=
  w.normal_restrict σ S v.freq.1.le Y v.ending_mem.2 (ite_eq_left he)

end GsqgSingular.Propagator.StripProfile
