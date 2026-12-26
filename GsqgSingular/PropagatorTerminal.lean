module

public import GsqgSingular.PropagatorEmbedding
public import GsqgSingular.BandSmoothForced
public import GsqgSingular.HyperplaneChoice

@[expose] public section

/-! # Uniform graph lifts of the frozen lines and the off-band normal

The zero-source resolvent estimate gives both eigenlines. For a
negative eigenvalue we reverse the signed frequency. No lower bound
on the eigenvalue or separation from the threshold is used.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open Band (Scales density both parity graphRow graphAction)
open Hyperplane (FullGraph Graph graphMap graphMap_ae graph_action ResolventEquation
  atFrequency Choice meanTerminal)

variable {ε α R k ζ h : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem eigen_equation {Y : Graph (density φ)} (he : atFrequency σ w.bump.profile k 0 Y = ζ • Y) :
    ResolventEquation (density φ) (α-1) k ζ 0 (graphMap σ w.bump.profile Y) := by
  have ha := graphMap_ae σ w.bump.profile (atFrequency σ w.bump.profile k 0 Y)
  have hc : graphMap σ w.bump.profile (atFrequency σ w.bump.profile k 0 Y) =
      ζ • graphMap σ w.bump.profile Y := by rw [he,map_smul]
  rw [hc] at ha
  filter_upwards [graph_action σ w.bump.profile k 0 Y,graphMap_ae σ w.bump.profile Y,
    ha,Lp.coeFn_smul ζ (graphMap σ w.bump.profile Y)] with z hz hy h₁ h₂
  have hr : graphRow (α-1) k (graphMap σ w.bump.profile Y) z =ᵐ[both (density φ)]
      graphRow (α-1) k (parity Y.fst Y.snd) z := by
    filter_upwards [graphMap_ae σ w.bump.profile Y] with t ht
    rw [graphRow,graphRow,ht]
  have hv : graphAction (density φ) (α-1) k 0 (graphMap σ w.bump.profile Y) z =
      graphAction (density φ) (α-1) k 0 (parity Y.fst Y.snd) z := by
    rw [graphAction,graphAction,integral_congr_ae hr,hy]
  refine ⟨hz.1.congr hr.symm,?_⟩
  rw [hv,hz.2,← h₁,h₂,Pi.smul_apply,Complex.real_smul,sub_self,Pi.zero_apply]

include σ in
theorem frozen_trace (M : ℕ) :
    ∃ K ≥ 1, ∀ {k ζ : ℝ}, k ≠ 0 → ∀ Y : Graph (density φ),
      atFrequency σ w.bump.profile k 0 Y = ζ • Y →
      ∃ y : Jet (domain ε) M, w.embed M y = graphMap σ w.bump.profile Y ∧
        ‖y‖ ≤ K*‖w.embed M y‖ := by
  obtain ⟨C,_,hr⟩ := Band.forced_regular σ w.bump M
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro k ζ hk Y he
  let f := graphMap σ w.bump.profile Y
  have hf : ResolventEquation (density φ) (α-1) k ζ 0 f := w.eigen_equation σ he
  have hreg (q r : ℝ) (hq : q ≠ 0) (h₀ : 0 ≤ r)
      (h : ResolventEquation (density φ) (α-1) q r 0 f) :
      ∃ y : Jet (domain ε) M, w.embed M y = f ∧ ‖y‖ ≤ max 1 C * ‖w.embed M y‖ := by
    obtain ⟨y,hy,hb⟩ := hr q r hq h₀ f 0 0 (Band.Smooth.jet_zero ε M le_rfl) h
    have hfy : w.embed M y = f := Lp.ext ((w.embed_ae y).trans hy)
    refine ⟨y,hfy,?_⟩
    rw [zero_div,add_zero] at hb
    rw [hfy]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rcases le_total 0 ζ with hz|hz
  · exact hreg k ζ hk hz hf
  · exact hreg (-k) (-ζ) (neg_ne_zero.mpr hk) (neg_nonneg.mpr hz)
      (by simpa only [neg_zero] using hf.neg_frequency)

def meanJet (M : ℕ) : Jet (domain ε) M :=
  ofContDiffOn _ M (domain_geometry w.width w.thin).2
    (fun _ => Complex.I) contDiffOn_const

omit [IsProbabilityMeasure (density φ)] in
theorem meanJet_value (M : ℕ) {z : ℝ} (hz : z ∈ domain ε) :
    value 0 (w.meanJet M) z = Complex.I := by
  rw [value,Compactness.rep_of_mem _ hz,component_eq _ _ (Nat.zero_le M),
    meanJet,coord_ofContDiffOn]
  change iteratedDerivWithin 0 (fun _ : ℝ => Complex.I) (domain ε) z = Complex.I
  rw [iteratedDerivWithin_zero]

theorem mean_embed (M : ℕ) :
    w.embed M (w.meanJet M) = graphMap σ w.bump.profile (meanTerminal (density φ)) := by
  apply Lp.ext
  filter_upwards [w.ae_domain,w.embed_ae (w.meanJet M),
    graphMap_ae σ w.bump.profile (meanTerminal (density φ)),
    Hyperplane.both_abs σ w.bump.profile (Band.e_ae (density φ))] with z hz he hg h₁
  rw [he,w.meanJet_value _ hz,hg]
  change Complex.I = parity 0 (Band.e (density φ)) z
  simp [parity,h₁]

include σ in
theorem mean_norm_pos (M : ℕ) : 0 < ‖w.embed M (w.meanJet M)‖ := by
  rw [w.mean_embed σ]
  apply norm_pos_iff.mpr
  intro he
  apply Hyperplane.meanTerminal_ne (density φ)
  apply Hyperplane.graphMap_injective σ w.bump.profile
  rw [he,map_zero]

theorem terminal_trace (M : ℕ) :
    ∃ K ≥ 1, ∀ {k h : ℝ}, 0 < k →
      ∀ {P : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)},
      Choice (density φ) (α-1) k h P Y →
      ∃ y : Jet (domain ε) M, w.embed M y = graphMap σ w.bump.profile Y ∧
        ‖y‖ ≤ K*‖w.embed M y‖ := by
  obtain ⟨K,hK,he⟩ := w.frozen_trace σ M
  let D := ‖w.meanJet M‖ / ‖w.embed M (w.meanJet M)‖
  have hm : ‖w.meanJet M‖ ≤ max K D * ‖w.embed M (w.meanJet M)‖ :=
    (div_le_iff₀ (w.mean_norm_pos σ M)).mp (le_max_right _ _)
  refine ⟨max K D,hK.trans (le_max_left _ _),?_⟩
  intro k h hk P Y hv
  cases hv with
  | stable => exact ⟨_,w.mean_embed σ M,hm⟩
  | @band a x y ha hx hu =>
    unfold Hyperplane.bandTerminal
    split
    · have hx₀ : x ≠ (0:Band.Space (density φ)) :=
        fun h₀ => by simp [h₀] at hx
      have hd := (Hyperplane.mode_eigenpair σ w.bump.profile hk le_rfl ha hx₀ hu).decay
      obtain ⟨y,hy,hb⟩ := he hk.ne' _ hd
      exact ⟨y,hy,hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    · exact ⟨_,w.mean_embed σ M,hm⟩

end GsqgSingular.Propagator.StripProfile
