module

public import GsqgSingular.PropagatorLift
public import GsqgSingular.PropagatorFlat
public import GsqgSingular.PropagatorSchedule
public import GsqgSingular.HyperplaneNormalGraph

@[expose] public section

/-! # Continuous dependence of the actual backward graph normal

Solve with constantly extended coefficients on a common time interval.
The restriction agrees with the normal of the spectral evolution. Its
value at the varying initial time depends continuously on the data in
every available jet norm.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density)
open Hyperplane (Schedule FullGraph Graph graphMap graphFlat graphFlat_ae graphFlat_norm)
open scoped Topology

variable {ε α R a b s d k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (S : Schedule s b d)

def extendedField (M : ℕ) (hs : s ∈ Icc a b) (hk : 0 ≤ k) :=
  (extendSchedule S hs hk).operator (w.graphMatrix M)

theorem extendedField_cont (M : ℕ) (hs : s ∈ Icc a b) (hk : 0 ≤ k) :
    ContinuousOn (w.extendedField S M hs hk) (Icc a b) :=
  (extendSchedule S hs hk).continuousOn_operator (w.continuous_graphMatrix M).continuousOn

theorem extendedField_eq (M : ℕ) (hs : s ∈ Icc a b) (hk : 0 ≤ k) :
    EqOn (w.extendedField S M hs hk) (w.jetField S M k) (Icc s b) := by
  intro t ht
  change w.graphMatrix M (S.lam (max s t)*k,S.shear (max s t)) = _
  rw [max_eq_right ht.1]
  rfl

def normalJet (hs : s ∈ Icc a b) (hk : 0 ≤ k) (y : Jet (domain ε) M) (t : ℝ) :=
  flow (w.extendedField_cont S M hs hk) b t y

theorem normalJet_solves (hs : s ∈ Icc a b) (hk : 0 ≤ k) (y : Jet (domain ε) M) :
    Solves (w.jetField S M k) (jetForcing S k 0) s b b y (w.normalJet S hs hk y) := by
  have hX := (flow_solves (w.extendedField_cont S M hs hk)
    (right_mem_Icc.mpr (hs.1.trans hs.2)) y).restrict hs (right_mem_Icc.mpr hs.2)
  refine ⟨hX.1,hX.2.1,?_⟩
  filter_upwards [hX.2.2] with t ht hr
  have hv := ht hr
  rw [w.extendedField_eq S M hs hk hr] at hv
  simp only [jetForcing,Pi.zero_apply,smul_zero]
  exact hv

def normalInitial (hs : s ∈ Icc a b) (hk : 0 ≤ k) (y : Jet (domain ε) M) :=
  w.flat M (w.normalJet S hs hk y s)

variable {I : Type*} {l : Filter I} {s' d' k' : I → ℝ} (S' : ∀ i, Schedule (s' i) b (d' i))

theorem normalInitial_tendsto
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hk : 0 ≤ k) (hk' : ∀ i, 0 ≤ k' i)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc a b))
    (hf : Tendsto k' l (𝓝 k)) (hu : Tendsto s' l (𝓝 s))
    {y : Jet (domain ε) M} {y' : I → Jet (domain ε) M} (hy : Tendsto y' l (𝓝 y)) :
    Tendsto (fun i => w.normalInitial (S' i) (hs' i) (hk' i) (y' i))
      l (𝓝 (w.normalInitial S hs hk y)) := by
  have hab := hs.1.trans hs.2
  have he := extendSchedule_converges S S' hs hs' hk hk' hlam hshear hf
  have ha := he.generator_integral hab (w.continuous_graphMatrix M).continuousOn
  have h := flow_apply_tendsto (w.extendedField_cont S M hs hk)
    (fun i => w.extendedField_cont (S' i) M (hs' i) (hk' i)) (right_mem_Icc.mpr hab)
    (fun _ => right_mem_Icc.mpr hab) hs hs' ha tendsto_const_nhds hu hy
  exact ((w.flat M).continuous.tendsto _).comp h

variable [IsProbabilityMeasure (density φ)] (σ : Scales (α-1) R ε)
    {Y : Graph (density φ)} {y : Jet (domain ε) M}

theorem normalJet_embed (hs : s ∈ Icc a b) (hk : 0 ≤ k)
    (hy : w.embed M y = graphMap σ w.bump.profile Y) :
    ∀ r ∈ Icc s b, w.embed M (w.normalJet S hs hk y r) = S.normalGraph σ w.bump.profile hk Y r := by
  have he := w.jet_solution σ S (w.normalJet_solves S hs hk y)
  have h₀ : (fun _ : ℝ => w.embed M (0 : Jet (domain ε) M)) = 0 := by
    funext
    exact map_zero _
  simp only [hy,Pi.zero_apply,h₀] at he
  have hi : IntervalIntegrable (0 : ℝ → FullGraph (density φ)) volume s b :=
    intervalIntegrable_const
  obtain ⟨_,_,hu⟩ := S.graph_ivp σ w.bump.profile hk hi
    (right_mem_Icc.mpr hs.2) (graphMap σ w.bump.profile Y)
  exact fun _ hr => ((hu _ he hr).symm.trans
    (hu _ (S.normalGraph_solves σ w.bump.profile hk hs.2 Y) hr))

theorem normalInitial_embed (hs : s ∈ Icc a b) (hk : 0 ≤ k)
    (hy : w.embed M y = graphMap σ w.bump.profile Y) :
    w.embed M (w.normalInitial S hs hk y) =
      graphFlat σ w.bump.profile (S.normalGraph σ w.bump.profile hk Y s) := by
  apply w.embed_flat
  rw [w.normalJet_embed S σ hs hk hy _ (left_mem_Icc.mpr hs.2)]
  exact graphFlat_ae σ w.bump.profile _

theorem normalInitial_nonzero (hs : s ∈ Icc a b) (hk : 0 ≤ k)
    (hy : w.embed M y = graphMap σ w.bump.profile Y) (hY : Y ≠ 0) :
    w.embed M (w.normalInitial S hs hk y) ≠ 0 := by
  rw [← norm_ne_zero_iff,w.normalInitial_embed S σ hs hk hy,graphFlat_norm,norm_ne_zero_iff]
  exact S.normalGraph_nonzero σ w.bump.profile hk hY (left_mem_Icc.mpr hs.2)

end GsqgSingular.Propagator.StripProfile
