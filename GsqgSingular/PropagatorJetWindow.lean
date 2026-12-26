module

public import GsqgSingular.PropagatorJetSelection

@[expose] public section

/-! # Dependence at either terminal time of the two-window problem

The terminal time is fixed while the start varies. This covers the
early junction, the horizon itself, and the inhomogeneous terminal
condition of the principal wave. The initial value converges in every
jet order independently of the order used to measure the source.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density)
open Hyperplane (Schedule FullGraph Graph Choice)
open scoped Topology

variable {I : Type*} {l : Filter I} {a b t s : ℝ} {s' : I → ℝ}

theorem initial_of_extended {E : Type*} [UniformSpace E] {X : ℝ → E} {X' : I → ℝ → E}
    (hs : s ∈ Icc a t) (hs' : ∀ i, s' i ∈ Icc a t)
    (hx : TendstoUniformlyOn (fun i => extendLeft (s' i) (X' i)) (extendLeft s X) l (Icc a t)) :
    Tendsto (fun i => X' i (s' i)) l (𝓝 (X s)) := by
  have hu := hx.tendsto_at (left_mem_Icc.mpr (hs.1.trans hs.2))
  simp only [extendLeft,max_eq_left hs.1,
    show ∀ i, max (s' i) a = s' i from fun i => max_eq_left (hs' i).1] at hu
  exact hu

theorem source_restrict_tendsto {E : Type*} [NormedAddCommGroup E] {N : ℝ → E} {N' : I → ℝ → E}
    (ht : t ∈ Icc a b)
    (hN : IntervalIntegrable N volume a b) (hN' : ∀ i, IntervalIntegrable (N' i) volume a b)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖N r - N' i r‖) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in a..t, ‖N r - N' i r‖) l (𝓝 0) := by
  apply squeeze_zero _ _ hg
  · exact fun i => intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
  · exact fun i => intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (.of_forall fun _ => norm_nonneg _) (hN.sub (hN' i)).norm

namespace StripProfile

variable {ε α R d k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (S : Schedule s b d)
    {d' : I → ℝ} (S' : ∀ i, Schedule (s' i) b (d' i))
    {Y : Graph (density φ)} {z : ℂ} {z' : I → ℂ}
    {N X : ℝ → Jet (domain ε) M} {N' X' : I → ℝ → Jet (domain ε) M}

theorem ev_cont_selected
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a t) (hs' : ∀ i, s' i ∈ Icc a t) (hk : 0 ≤ k)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc a b))
    (hu : Tendsto s' l (𝓝 s))
    (hN : IntervalIntegrable N volume a b) (hN' : ∀ i, IntervalIntegrable (N' i) volume a b)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖N r - N' i r‖) l (𝓝 0))
    (hX : Solves (w.jetField S M k) (jetForcing S k N) s b s (X s) X)
    (hX' : ∀ i, Solves (w.jetField (S' i) M k)
      (jetForcing (S' i) k (N' i)) (s' i) b (s' i) (X' i (s' i)) (X' i))
    {κ h : ℝ} {P : Graph (density φ) →L[ℝ] Graph (density φ)}
    (hκ : 0 < κ) (hw : Choice (density φ) (α-1) κ h P Y)
    (hL : (S.restrict le_rfl ht.2).GraphLine σ w.bump.profile hk Y
      (fun r => w.embed M (N r)) z (fun r => w.embed M (X r)))
    (hL' : ∀ i, ((S' i).restrict le_rfl ht.2).GraphLine σ w.bump.profile hk Y
      (fun r => w.embed M (N' i r)) (z' i) (fun r => w.embed M (X' i r))) (hz : Tendsto z' l (𝓝 z)) :
    TendstoUniformlyOn (fun i => extendLeft (s' i) (X' i)) (extendLeft s X) l (Icc a b) ∧
    ∀ m : ℕ, ∃ (x : Jet (domain ε) m) (x' : I → Jet (domain ε) m),
      w.embed m x = w.embed M (X s) ∧ (∀ i, w.embed m (x' i) = w.embed M (X' i (s' i))) ∧
      Tendsto x' l (𝓝 x) := by
  let U := S.restrict le_rfl ht.2
  let U' (i : I) := (S' i).restrict le_rfl ht.2
  have hm : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hlamR := hlam.mono hm
  have hB := hshear.mono hm
  have hi := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  obtain ⟨_,_,hy⟩ := w.terminal_trace σ M
  obtain ⟨y,hy,_⟩ := hy hκ hw
  have h₀ := w.selected_jet_tendstoUniformlyOn σ U U' hs hs' hk (fun _ => hk)
    hlamR hB tendsto_const_nhds hu (hN.mono_set hi) (fun i => (hN' i).mono_set hi)
    (source_restrict_tendsto ht hN hN' hg)
    (hX.restrict (left_mem_Icc.mpr (hm hs).2) ⟨hs.2,ht.2⟩)
    (fun i => (hX' i).restrict (left_mem_Icc.mpr (hm (hs' i)).2) ⟨(hs' i).2,ht.2⟩)
    hy hw.nonzero hL hL' hz
  have hx := initial_of_extended hs hs' h₀
  refine ⟨w.jet_tendstoUniformlyOn S S' (hm hs) (fun i => hm (hs' i)) hk (fun _ => hk)
    hlam hshear tendsto_const_nhds hu hN hN' hg hX hX' hx,fun m => ?_⟩
  exact w.initial_lift_tendsto σ U U' m hs hs' hk hlamR hB hu hκ hw hL.line
    (fun i => (hL' i).line) (((w.embed M).continuous.tendsto _).comp hx)

end StripProfile
end GsqgSingular.Propagator
