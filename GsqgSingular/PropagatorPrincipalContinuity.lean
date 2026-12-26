module

public import GsqgSingular.PropagatorPrincipalLift
public import GsqgSingular.PropagatorJetWindow

@[expose] public section

/-! # All-order continuity of the principal wave

The frozen vector and terminal projection remain fixed as in ev:cont.
We identify each moving solution by its projection, its initial line,
and the graph equation. The conclusion is simultaneous in the finite
orders at fixed scale.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density Space)
open Hyperplane (Schedule Graph FullGraph principalProjection growing modeTerminal
  principal_choice graphMap)
open scoped Topology RealInnerProductSpace

variable {ε α R a s b d l μ z r₀ : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (S : Schedule s b d) {x y : Space (density φ)}
    {I : Type*} {p : Filter I} {s' d' : I → ℝ}
    (S' : ∀ i, Schedule (s' i) b (d' i))
    {X : ℝ → FullGraph (density φ)} {X' : I → ℝ → FullGraph (density φ)}

theorem ev_cont_wave (hl : 0 < l) (hμ : 0 < μ) (hx : ⟪Band.e (density φ),x⟫ = 1)
    (hm : Band.Mode (density φ) (α-1) l 0 μ x y)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) p (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) p (Icc a b))
    (hu : Tendsto s' p (𝓝 s))
    (hX : S.GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
      (modeTerminal x y) (graphMap σ w.bump.profile (z • growing x y)) r₀ X)
    (hX' : ∀ i, (S' i).GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
      (modeTerminal x y) (graphMap σ w.bump.profile (z • growing x y)) r₀ (X' i)) :
    ∀ m : ℕ, ∃ (U : ℝ → Jet (domain ε) m) (U' : I → ℝ → Jet (domain ε) m),
      Solves (w.jetField S m 1) 0 s b s (U s) U ∧
      (∀ i, Solves (w.jetField (S' i) m 1) 0 (s' i) b (s' i) (U' i (s' i)) (U' i)) ∧
      (∀ r ∈ Icc s b, w.embed m (U r) = X r) ∧
      (∀ i, ∀ r ∈ Icc (s' i) b, w.embed m (U' i r) = X' i r) ∧
      TendstoUniformlyOn (fun i => extendLeft (s' i) (U' i)) (extendLeft s U) p (Icc a b) ∧
      Tendsto (fun i => U' i (s' i)) p (𝓝 (U s)) := by
  intro m
  have hY := w.smooth_terminal σ (mul_pos hl zero_lt_one) (principal_choice hμ hx hm)
  obtain ⟨u,hy⟩ := hY m
  obtain ⟨U,hU,he,hL⟩ := w.principal_lift σ m hs.2 hY hX (w.principal_line σ hl hμ hx hm hX)
  choose U' hU' he' hL' using fun i => w.principal_lift σ m (hs' i).2 hY (hX' i)
    (w.principal_line σ hl hμ hx hm (hX' i))
  have hN : IntervalIntegrable (0 : ℝ → Jet (domain ε) m) volume a b := intervalIntegrable_const
  have hg : Tendsto (fun _ : I => ∫ _r in a..b,
      ‖(0 : Jet (domain ε) m) - 0‖) p (𝓝 0) := by
    simp only [sub_self,norm_zero,intervalIntegral.integral_zero]
    exact tendsto_const_nhds
  have h := w.selected_jet_tendstoUniformlyOn σ S S' hs hs' zero_le_one (fun _ => zero_le_one)
    hlam hshear tendsto_const_nhds hu hN (fun _ => hN) hg hU hU' hy
    (principal_choice hμ hx hm).nonzero hL hL' tendsto_const_nhds
  refine ⟨U,U',?_,?_,he,he',h,initial_of_extended hs hs' h⟩
  · have hf : jetForcing S 1 (0 : ℝ → Jet (domain ε) m) = 0 := by
      funext
      simp [jetForcing]
    rwa [hf] at hU
  · intro i
    have hf : jetForcing (S' i) 1 (0 : ℝ → Jet (domain ε) m) = 0 := by
      funext
      simp [jetForcing]
    rw [← hf]
    exact hU' i

end GsqgSingular.Propagator.StripProfile
