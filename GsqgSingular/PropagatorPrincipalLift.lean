module

public import GsqgSingular.PropagatorSmooth
public import GsqgSingular.HyperplanePrincipalGraph

@[expose] public section

/-! # Principal-wave data for the continuity theorem -/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open Band (Scales density Space)
open Hyperplane
open scoped Topology RealInnerProductSpace

variable {ε α R a b d l μ z r₀ : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {S : Schedule a b d} {P : Graph (density φ) →L[ℝ] Graph (density φ)}
    {x y : Space (density φ)} {Y : Graph (density φ)}
    {g : FullGraph (density φ)} {X : ℝ → FullGraph (density φ)}

theorem principal_line (hl : 0 < l) (hμ : 0 < μ) (hx : ⟪Band.e (density φ),x⟫ = 1)
    (hm : Band.Mode (density φ) (α-1) l 0 μ x y)
    (hX : S.GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
      (modeTerminal x y) (graphMap σ w.bump.profile (z • growing x y)) r₀ X) :
    S.GraphLine σ w.bump.profile zero_le_one (modeTerminal x y) 0
      (graphBracket σ w.bump.profile (graphMap σ w.bump.profile (modeTerminal x y))
        (r₀ • graphMap σ w.bump.profile (z • growing x y))) X := by
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have he := mode_eigenpair σ w.bump.profile hl le_rfl hμ hx' hm
  refine hX.asLine (fun _ => project_zero he.pair) ?_
  unfold principalProjection
  rw [graphProjection_real,map_smul,project_apply,div_self he.pair,one_smul]

theorem smooth_principal (hab : a ≤ b)
    (hY : w.SmoothGraph (graphMap σ w.bump.profile Y))
    (hX : S.GraphPrincipal σ w.bump.profile zero_le_one P Y g r₀ X) :
    ∀ r ∈ Icc a b, w.SmoothGraph (X r) := by
  obtain ⟨c,hc⟩ := hX.line
  apply w.smooth_homogeneous σ hab zero_le_one hX.solution
  rw [hc]
  exact w.smooth_initial_line σ hab zero_le_one hY c

theorem principal_lift (m : ℕ) (hab : a ≤ b)
    (hY : w.SmoothGraph (graphMap σ w.bump.profile Y))
    (hX : S.GraphPrincipal σ w.bump.profile zero_le_one P Y g r₀ X)
    {ζ : ℂ} (hL : S.GraphLine σ w.bump.profile zero_le_one Y 0 ζ X) :
    ∃ U : ℝ → Jet (domain ε) m,
      Solves (w.jetField S m 1) (jetForcing S 1 0) a b a (U a) U ∧
      (∀ r ∈ Icc a b, w.embed m (U r) = X r) ∧
      S.GraphLine σ w.bump.profile zero_le_one Y (fun _ => w.embed m 0) ζ
        (fun r => w.embed m (U r)) := by
  have ha := left_mem_Icc.mpr hab
  obtain ⟨x,hx⟩ := w.smooth_principal σ hab hY hX a ha m
  have hN : IntervalIntegrable (0 : ℝ → Jet (domain ε) m) volume a b := intervalIntegrable_const
  obtain ⟨U,hU,hu,he⟩ := w.jet_ivp σ S zero_le_one hN ha x
  have hn : (fun _ : ℝ => w.embed m (0 : Jet (domain ε) m)) = 0 := by
    funext
    exact map_zero _
  have heq := he X (by simp only [Pi.zero_apply,hn,hx]; exact hX.solution)
  refine ⟨U,⟨hU.1,rfl,hU.2.2⟩,heq,⟨⟨hu.1,rfl,hu.2.2⟩,?_,?_⟩⟩
  · rw [show w.embed m (U a) = X a from heq ha]
    exact hL.line
  · rw [show w.embed m (U b) = X b from heq (right_mem_Icc.mpr hab)]
    exact hL.terminal

end GsqgSingular.Propagator.StripProfile
