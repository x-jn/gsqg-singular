module

public import GsqgSingular.PropagatorJetContinuity
public import GsqgSingular.HyperplaneBoundary

@[expose] public section

/-! # Dependence of a constrained mode from the terminal bracket alone

Subtract the response with zero initial data. The terminal bracket
of that response is continuous by the usual initial value problem.
Dividing the remaining bracket by the squared norm of the backward
normal recovers the selected scalar without any source regularity
beyond integrability in the same jet space.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density)
open Hyperplane (Schedule FullGraph Graph Choice graphMap graphFlat graphBracket
  graphBracket_inner graphBracket_flat graphFlat_norm)
open scoped Topology ComplexInnerProductSpace

variable {ε α R a b s d k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (S : Schedule s b d)
    {Y : Graph (density φ)} {y : Jet (domain ε) M} {z : ℂ}
    {N X P : ℝ → Jet (domain ε) M}

theorem graphLine_start (hs : s ∈ Icc a b) (hk : 0 ≤ k)
    (hy : w.embed M y = graphMap σ w.bump.profile Y) (hY : Y ≠ 0)
    (hN : IntervalIntegrable N volume s b)
    (hP : Solves (w.jetField S M k) (jetForcing S k N) s b s 0 P)
    (hX : S.GraphLine σ w.bump.profile hk Y (fun r => w.embed M (N r))
      z (fun r => w.embed M (X r))) :
    X s = ((2*z - ⟪graphFlat σ w.bump.profile (graphMap σ w.bump.profile Y),
      w.embed M (P b)⟫) / (‖w.embed M (w.normalInitial S hs hk y)‖ : ℂ)^2) •
        w.normalInitial S hs hk y := by
  have hi : IntervalIntegrable (fun r => w.embed M (N r)) volume s b :=
    ⟨(w.embed M).integrable_comp hN.1,(w.embed M).integrable_comp hN.2⟩
  have hP' := w.jet_solution σ S hP
  have hp : S.GraphSolution (α-1) k (fun r => w.embed M (N r)) s (w.embed M (P s))
      (fun r => w.embed M (P r)) := ⟨hP'.1,rfl,hP'.2.2⟩
  have ht := (S.graph_target σ w.bump.profile hk hs.2 Y hi hX.solution).trans
    (S.graph_target σ w.bump.profile hk hs.2 Y hi hp).symm
  obtain ⟨c,hc⟩ := hX.line
  change w.embed M (X s) = c • graphFlat σ w.bump.profile
    (S.normalGraph σ w.bump.profile hk Y s) at hc
  have he := congrArg (fun t : ℂ => 2*t) ht
  simp only [hX.terminal,hc,hP.2.1,map_zero,mul_sub,graphBracket_flat] at he
  rw [← graphBracket_inner,← graphBracket_inner,inner_zero_right,sub_zero] at he
  have hn := S.normalGraph_nonzero σ w.bump.profile hk hY (left_mem_Icc.mpr hs.2)
  have hne := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  apply w.embed_injective M
  rw [map_smul,w.normalInitial_embed S σ hs hk hy,hc,graphFlat_norm,← he,
    sub_sub_cancel,mul_div_cancel_right₀ _ hne]

variable {I : Type*} {l : Filter I} {s' d' k' : I → ℝ} (S' : ∀ i, Schedule (s' i) b (d' i))
    {N' X' : I → ℝ → Jet (domain ε) M} {z' : I → ℂ}

theorem selected_jet_tendstoUniformlyOn
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hk : 0 ≤ k) (hk' : ∀ i, 0 ≤ k' i)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc a b))
    (hf : Tendsto k' l (𝓝 k)) (hu : Tendsto s' l (𝓝 s))
    (hN : IntervalIntegrable N volume a b) (hN' : ∀ i, IntervalIntegrable (N' i) volume a b)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖N r - N' i r‖) l (𝓝 0))
    (hX : Solves (w.jetField S M k) (jetForcing S k N) s b s (X s) X)
    (hX' : ∀ i, Solves (w.jetField (S' i) M (k' i))
      (jetForcing (S' i) (k' i) (N' i)) (s' i) b (s' i) (X' i (s' i)) (X' i))
    (hy : w.embed M y = graphMap σ w.bump.profile Y) (hY : Y ≠ 0)
    (hL : S.GraphLine σ w.bump.profile hk Y (fun r => w.embed M (N r))
      z (fun r => w.embed M (X r)))
    (hL' : ∀ i, (S' i).GraphLine σ w.bump.profile (hk' i) Y (fun r => w.embed M (N' i r))
      (z' i) (fun r => w.embed M (X' i r))) (hz : Tendsto z' l (𝓝 z)) :
    TendstoUniformlyOn (fun i => extendLeft (s' i) (X' i)) (extendLeft s X) l (Icc a b) := by
  have hi := restrict_integrable hs hN
  have hi' (i : I) := restrict_integrable (hs' i) (hN' i)
  obtain ⟨P,hP,_⟩ := strong_exists_unique (w.jetField_continuousOn S M k)
    (jetForcing_integrable S hs.2 k hi) (left_mem_Icc.mpr hs.2) 0
  choose P' hP' _ using fun i => strong_exists_unique (w.jetField_continuousOn (S' i) M (k' i))
    (jetForcing_integrable (S' i) (hs' i).2 (k' i) (hi' i)) (left_mem_Icc.mpr (hs' i).2) 0
  have hp := w.jet_tendstoUniformlyOn S S' hs hs' hk hk' hlam hshear hf hu
    hN hN' hg hP hP' tendsto_const_nhds
  have hp₁ := hp.tendsto_at (right_mem_Icc.mpr (hs.1.trans hs.2))
  have hp₂ : Tendsto (fun i => P' i b) l (𝓝 (P b)) := by
    simp only [extendLeft,max_eq_right hs.2,
      show ∀ i, max (s' i) b = b from fun i => max_eq_right (hs' i).2] at hp₁
    exact hp₁
  have hp₃ := ((w.embed M).continuous.tendsto _).comp hp₂
  have hp₄ := (tendsto_const_nhds (x := graphFlat σ w.bump.profile
    (graphMap σ w.bump.profile Y))).inner (𝕜 := ℂ) hp₃
  have hn := w.normalInitial_tendsto S S' hs hs' hk hk' hlam hshear hf hu
    (y := y) tendsto_const_nhds
  have hd := (((w.embed M).continuous.tendsto _).comp hn).norm.ofReal.pow 2
  have he := w.normalInitial_nonzero S σ hs hk hy hY
  have hne := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he))
  have hc := ((((tendsto_const_nhds (x := (2:ℂ))).mul hz).sub hp₄).div hd hne).smul hn
  apply w.jet_tendstoUniformlyOn S S' hs hs' hk hk' hlam hshear hf hu hN hN' hg hX hX'
  rw [w.graphLine_start σ S hs hk hy hY hi hP hL]
  exact hc.congr' (.of_forall fun i =>
    (w.graphLine_start σ (S' i) (hs' i) (hk' i) hy hY (hi' i) (hP' i) (hL' i)).symm)

end GsqgSingular.Propagator.StripProfile
