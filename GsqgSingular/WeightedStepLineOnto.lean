/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepTraceLine

@[expose] public section

/-!
# Surjectivity onto the selected initial line

To prescribe an initial vector in the line, follow a linear path
which reaches zero at the prescribed terminal time. Its residual
defines a continuous potential since the frequency and the stretching
factor are nonzero. This is a test of the linear inverse only.
-/

noncomputable section

set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (jetForcing)
open Band (Scales density)

variable {α ε R s δ k L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}

theorem affine_response (w : StripProfile α ε φ) (S : Schedule s 0 δ)
    (hf : ∀ t ∈ Icc s 0, 0 < S.lam t) (hk : k ≠ 0) (e : ℝ)
    (x : Jet (domain ε) M) :
    ∃ N X : Course ε M s, IsResponse w S k N X ∧
      ∀ t ∈ Icc s 0, extend X t = ((t-e:ℝ):ℂ) • x := by
  let A := w.jetField S M k
  let X : ℝ → Jet (domain ε) M := fun t => ((t-e:ℝ):ℂ) • x
  let c : ℝ → ℂ := fun t => Complex.I * ((S.lam t*k:ℝ):ℂ)
  have hc : ContinuousOn c (Icc s 0) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (S.cont_lam.mul continuousOn_const))
  have hn (t : ℝ) (ht : t ∈ Icc s 0) : c t ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (hf _ ht).ne' hk))
  have hX : ContinuousOn X (Icc s 0) := by unfold X; fun_prop
  let N := fun t => (c t)⁻¹ • (x - A t (X t))
  have hN : ContinuousOn N (Icc s 0) :=
    (hc.inv₀ hn).smul (continuousOn_const.sub ((w.jetField_continuousOn S M k).clm_apply hX))
  have he : EqOn (extend (curve hX)) X (Icc s 0) := fun _ ht => extend_on _ ht
  refine ⟨curve hN,curve hX,?_,fun _ ht => he ht⟩
  intro t ht
  have he' : extend (curve hN) t = N t := extend_on _ ht
  have hd : HasDerivAt X x t := by
    simpa only [Complex.ofReal_one,one_smul] using!
      (((hasDerivAt_id' t).sub_const e).ofReal_comp.smul_const x)
  rw [he ht,jetForcing,he']
  change HasDerivWithinAt _ (A t (X t) + c t • ((c t)⁻¹ • (x - A t (X t)))) _ _
  rw [smul_inv_smul₀ (hn _ ht),add_comm (A t (X t)),sub_add_cancel]
  exact hd.hasDerivWithinAt.congr_of_mem he ht

variable [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F)

theorem SelectedAt.onto_initial (m : ℕ) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t)
    (v : MotionWindow (R := R) (α := α) S (U k) (Y k) L f D k)
    (hs : s < v.ending) (z : ℂ) :
    ∃ N, w.embed m (h.lift m k N) =
      z • graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile s) := by
  let c : ℂ := ((s-v.ending:ℝ):ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs.ne)
  have hs₀ := v.join.1.trans v.join.2
  obtain ⟨x,hx⟩ := w.smooth_window_line σ v (z/c) M
  obtain ⟨N,X,hX,hp⟩ := affine_response w S hf v.freq.1.ne' v.ending x
  have h₀ : w.embed M (extend X s) =
      z • graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile s) := by
    rw [hp s (left_mem_Icc.mpr hs₀),_root_.map_smul,hx,smul_smul,mul_div_cancel₀ _ hc]
  have hsln := w.jet_solution σ S (response_solves_for w hs₀ hX
    (G := extend N) (fun _ _ => rfl))
  have hterm : graphBracket σ w.bump.profile (graphMap σ w.bump.profile (Y k))
      (w.embed M (extend X v.ending)) = 0 := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 from by norm_num)
    rw [← graphBracket_inner,hp _ v.ending_mem,sub_self,Complex.ofReal_zero,
      zero_smul,map_zero,inner_zero_right,mul_zero]
  have hfull := v.fullPath_unique σ w.bump.profile (embed_integrable w hs₀ N) hsln
    ⟨z,h₀⟩ hterm
  obtain ⟨_,hinit⟩ := (h.2.1 k v.freq.1 N).2 v.freq.2
  refine ⟨N,?_⟩
  rw [h.embed_lift]
  unfold LowInitial at hinit
  exact hinit.trans ((hfull (left_mem_Icc.mpr hs₀)).symm.trans h₀)

theorem SelectedAt.lift_nonzero (m : ℕ) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t)
    (hs : s < -D) (hD : 0 < D) (hk : k ≠ 0) (hb : |k| ≤ 7/2) :
    ∃ N, h.lift m k N ≠ 0 := by
  have hpos (l : ℝ) (hl : 0 < l) (hle : l ≤ 7/2) : ∃ N, h.lift m l N ≠ 0 := by
    obtain ⟨v,_⟩ := (h.2.1 l hl 0).2 hle
    have hse : s < v.ending := by
      unfold Window.ending
      split
      · exact hs.trans (neg_lt_zero.mpr hD)
      · exact hs
    obtain ⟨N,hN⟩ := h.onto_initial m hf v hse 1
    refine ⟨N,fun hz => ?_⟩
    have hn := v.normalPath_nonzero σ w.bump.profile (left_mem_Icc.mpr hse.le)
    have hh := congrArg norm hN
    rw [hz,map_zero,norm_zero,one_smul,graphFlat_norm] at hh
    exact hn (norm_eq_zero.mp hh.symm)
  rcases hk.lt_or_gt with hk | hk
  · obtain ⟨N,hn⟩ := hpos (-k) (neg_pos.mpr hk) (by rwa [abs_of_neg hk] at hb)
    refine ⟨barPath N,fun he => hn ?_⟩
    have h₁ := h.lift_bar m (-k) N
    rw [neg_neg,he] at h₁
    exact norm_eq_zero.mp ((bar_norm _).symm.trans
      ((congrArg norm h₁.symm).trans norm_zero))
  exact hpos k hk (by rwa [abs_of_pos hk] at hb)

end GsqgSingular.WeightedStep
