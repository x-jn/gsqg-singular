/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepParameter

@[expose] public section

/-!
# Dependence on the clock at negative and zero modes

The prescribed conjugacy transfers the estimates to negative modes,
including arbitrary orders in the initial trace.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open scoped Topology

variable {α ε R s δ k L f u D : ℝ} {φ : ℝ → ℝ} {M n : ℕ}
    {I : Type*} {l : Filter I} {s' δ' : I → ℝ}
    {w : StripProfile α ε φ} {X : Course ε M s} {X' : ∀ i, Course ε M (s' i)}

theorem barPath_norm (X : Course ε M s) : ‖barPath X‖ = ‖X‖ := by
  have h (Y : Course ε M s) : ‖barPath Y‖ ≤ ‖Y‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    rw [barPath_apply,bar_norm]
    exact Y.norm_coe_le_norm _
  exact le_antisymm (h X) (by simpa only [barPath_barPath] using h (barPath X))

theorem barPath_continuous : Continuous (barPath (a := s) (E := domain ε) (M := M)) := by
  apply Isometry.continuous
  refine Isometry.of_dist_eq fun X Y => ?_
  rw [dist_eq_norm,dist_eq_norm,←barPath_sub,barPath_norm]

theorem embed_bar_eq {x : Jet (domain ε) n} {z : Jet (domain ε) M}
    (h : w.embed n x = w.embed M z) :
    w.embed n (barJet x) = w.embed M (barJet z) := by
  apply Lp.ext
  filter_upwards [w.embed_ae (barJet x),w.embed_ae (barJet z),w.embed_ae x,w.embed_ae z]
    with y h₁ h₂ h₃ h₄
  rw [h] at h₃
  rw [h₁,h₂,value_bar,value_bar,← h₃,← h₄]

theorem ModeLimit.bar (h : ModeLimit w u l X X') :
    ModeLimit w u l (barPath X) (fun i => barPath (X' i)) := by
  constructor
  · simp only [common_bar]
    exact (barPath_continuous.tendsto _).comp h.1
  · intro m
    obtain ⟨x,x',hx,hx',ht⟩ := h.2 m
    refine ⟨barJet x,fun i => barJet (x' i),?_,fun i => ?_,?_⟩
    · rw [extend_bar,Function.comp_apply,barMap_apply]
      exact embed_bar_eq hx
    · rw [extend_bar,Function.comp_apply,barMap_apply]
      exact embed_bar_eq (hx' i)
    · exact (((barMap (domain ε) m).continuous).tendsto _).comp ht

theorem ModeLimit.zero (h : X = 0) (h' : ∀ i, X' i = 0) :
    ModeLimit w u l X X' := by
  constructor
  · simp only [h,h',common_zero]
    exact tendsto_const_nhds
  · intro m
    refine ⟨0,fun _ => 0,?_,fun i => ?_,tendsto_const_nhds⟩
    · rw [h,extend_zero,Pi.zero_apply,map_zero,map_zero]
    · rw [h',extend_zero,Pi.zero_apply,map_zero,map_zero]

variable [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {S : Schedule s 0 δ} (S' : ∀ i, Schedule (s' i) 0 (δ' i))
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
    {N : Course ε M s} {N' : ∀ i, Course ε M (s' i)}
    (F : Family ε M s) (F' : ∀ i, Family ε M (s' i))

/-- These are four of the conclusions of the moving lattice theorem.
The same frozen data must be used for every clock. -/
def SelectedAt (S : Schedule s 0 δ)
    (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ))
    (L f D : ℝ) (F : Family ε M s) : Prop :=
  (∀ k N, IsResponse w S k N (F k N)) ∧
  (∀ k, 0 < k → ∀ N, MovingInitial w σ S (U k) (Y k) L f D k N (F k N)) ∧
  (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
  (∀ N, F 0 N = 0)

theorem ev_cont_signed
    (hs : s ∈ Icc u 0) (hs' : ∀ i, s' i ∈ Icc u 0) (k : ℝ)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc u 0))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc u 0))
    (hu : Tendsto s' l (𝓝 s))
    (hg : Tendsto (fun i => ∫ r in u..0, ‖extend N r - extend (N' i) r‖) l (𝓝 0))
    (h : SelectedAt w σ S U Y L f D F)
    (h' : ∀ i, SelectedAt w σ (S' i) U Y L f D (F' i)) :
    ModeLimit w u l (F k N) (fun i => F' i k (N' i)) := by
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have h₀ : 0 < -k := neg_pos.mpr hk
    have hg' : Tendsto (fun i => ∫ r in u..0, ‖extend (barPath N) r -
        extend (barPath (N' i)) r‖) l (𝓝 0) := by
      simpa only [extend_bar,Function.comp_apply,barMap_apply,←barJet_sub,bar_norm] using hg
    have hh := ev_cont_positive w σ S' hs hs' h₀ hlam hshear hu hg'
      (h.1 (-k) (barPath N)) (fun i => (h' i).1 (-k) (barPath (N' i)))
      (h.2.1 _ h₀ _) (fun i => (h' i).2.1 _ h₀ _)
    simpa only [h.2.2.1,fun i => (h' i).2.2.1,barPath_barPath] using hh.bar
  · subst k
    exact ModeLimit.zero (h.2.2.2 _) (fun i => (h' i).2.2.2 _)
  · exact ev_cont_positive w σ S' hs hs' hk hlam hshear hu hg
      (h.1 k N) (fun i => (h' i).1 k (N' i))
      (h.2.1 _ hk _) (fun i => (h' i).2.1 _ hk _)

end GsqgSingular.WeightedStep

