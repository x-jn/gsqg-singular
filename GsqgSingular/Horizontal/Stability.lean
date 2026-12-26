/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Banach
public import GsqgSingular.Horizontal.WeightedPush

@[expose] public section

/-!
# Stability of the frequency pushforward

The defining test identities determine the output class uniquely for
any of the frequency measures. A difference bound on two input kernels
therefore gives an estimate in the Banach norm of their actual outputs.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} {S : Ω → ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Equality of the two integrals against any bounded measurable test. -/
def Tests (μ : Measure Ω) (S : Ω → ℝ) (M : Ω → X) (ν : Measure ℝ) (G : ℝ → X) : Prop :=
  ∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
    (∫ z, φ (S z) • M z ∂μ) = ∫ k, φ k • G k ∂ν

namespace Tests

variable {M N : Ω → X} {G H : ℝ → X}

omit [CompleteSpace X] in
theorem congr (h : Tests μ S M ν G) (he : G =ᵐ[ν] H) : Tests μ S M ν H := by
  intro φ hm hb
  rw [h φ hm hb]
  exact integral_congr_ae (he.mono fun k hk => congrArg (φ k • ·) hk)

theorem unique (h : Tests μ S M ν G) (h' : Tests μ S M ν H)
    (hG : Integrable G ν) (hH : Integrable H ν) : G =ᵐ[ν] H := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hG hH ?_
  intro s hs _
  let φ := s.indicator (fun _ => (1:ℂ))
  have hm : Measurable φ := measurable_const.indicator hs
  have hb : ∀ k, ‖φ k‖ ≤ 1 := by
    intro k
    by_cases hk : k ∈ s <;> simp [φ,hk]
  have he (F : ℝ → X) : (fun k => φ k • F k) = s.indicator F := by
    funext k
    by_cases hk : k ∈ s <;> simp [φ,hk]
  have ha := (h φ hm hb).symm.trans (h' φ hm hb)
  rwa [he, he, integral_indicator hs, integral_indicator hs] at ha

omit [CompleteSpace X] in
theorem congr_input (h : Tests μ S M ν G) (he : M =ᵐ[μ] N) : Tests μ S N ν G := by
  intro φ hm hb
  rw [← h φ hm hb]
  exact integral_congr_ae (he.symm.mono fun z hz => congrArg (φ (S z) • ·) hz)

omit [CompleteSpace X] in
theorem smul (c : ℂ) (h : Tests μ S M ν G) : Tests μ S (c • M) ν (c • G) := by
  intro φ hm hb
  simp only [Pi.smul_apply]
  simp_rw [smul_comm _ c]
  rw [integral_smul, integral_smul, h φ hm hb]

omit [CompleteSpace X] in
theorem add (hS : Measurable S) (h : Tests μ S M ν G) (h' : Tests μ S N ν H)
    (hM : Integrable M μ) (hN : Integrable N μ)
    (hG : Integrable G ν) (hH : Integrable H ν) : Tests μ S (M+N) ν (G+H) := by
  intro φ hm hb
  have hφ := (hm.comp hS).aestronglyMeasurable (μ := μ)
  have hn : ∀ᵐ z ∂μ, ‖φ (S z)‖ ≤ 1 := ae_of_all _ fun z => hb _
  have hy := hm.aestronglyMeasurable (μ := ν)
  have hx : ∀ᵐ k ∂ν, ‖φ k‖ ≤ 1 := ae_of_all _ hb
  have ha : Integrable (fun z => φ (S z) • M z) μ := hM.bdd_smul 1 hφ hn
  have hb' : Integrable (fun z => φ (S z) • N z) μ := hN.bdd_smul 1 hφ hn
  have hc : Integrable (fun k => φ k • G k) ν := hG.bdd_smul 1 hy hx
  have hd : Integrable (fun k => φ k • H k) ν := hH.bdd_smul 1 hy hx
  simp only [Pi.add_apply, smul_add]
  rw [integral_add ha hb', integral_add hc hd, h φ hm hb, h' φ hm hb]

omit [CompleteSpace X] in
theorem sub (hS : Measurable S) (h : Tests μ S M ν G) (h' : Tests μ S N ν H)
    (hM : Integrable M μ) (hN : Integrable N μ)
    (hG : Integrable G ν) (hH : Integrable H ν) : Tests μ S (M-N) ν (G-H) := by
  intro φ hm hb
  have hφ := (hm.comp hS).aestronglyMeasurable (μ := μ)
  have hn : ∀ᵐ z ∂μ, ‖φ (S z)‖ ≤ 1 := ae_of_all _ fun z => hb _
  have hy := hm.aestronglyMeasurable (μ := ν)
  have hx : ∀ᵐ k ∂ν, ‖φ k‖ ≤ 1 := ae_of_all _ hb
  have ha : Integrable (fun z => φ (S z) • M z) μ := hM.bdd_smul 1 hφ hn
  have hb' : Integrable (fun z => φ (S z) • N z) μ := hN.bdd_smul 1 hφ hn
  have hc : Integrable (fun k => φ k • G k) ν := hG.bdd_smul 1 hy hx
  have hd : Integrable (fun k => φ k • H k) ν := hH.bdd_smul 1 hy hx
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub ha hb', integral_sub hc hd, h φ hm hb, h' φ hm hb]

end Tests

namespace Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {W : Weights T} {M N : Ω → C(T, Jet E m)} {B : Ω → ℝ}

theorem coeff_add (u v : W.Space ν E m) :
    coeff (u+v) =ᵐ[ν] coeff u + coeff v := by
  filter_upwards [Lp.coeFn_add u.val v.val] with k hk
  change W.decode ((u.val + v.val) k) = W.decode (u.val k) + W.decode (v.val k)
  rw [hk, Pi.add_apply, decode_add]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem coeff_smul (c : ℂ) (u : W.Space ν E m) :
    coeff (c • u) =ᵐ[ν] c • coeff u := by
  filter_upwards [Lp.coeFn_smul c u.val] with k hk
  change W.decode ((c • u.val) k) = c • W.decode (u.val k)
  rw [hk]
  exact W.decode_smul c (u.val k)

theorem coeff_sub (u v : W.Space ν E m) :
    coeff (u-v) =ᵐ[ν] coeff u - coeff v := by
  filter_upwards [Lp.coeFn_sub u.val v.val] with k hk
  change W.decode ((u.val - v.val) k) = W.decode (u.val k) - W.decode (v.val k)
  rw [hk, Pi.sub_apply]
  exact smul_sub (W.bound : ℂ) (u.val k).1 (v.val k).1

variable [SigmaFinite μ] [SigmaFinite ν] [StandardBorelSpace Ω] [Nonempty Ω]

/-- The weighted pushforward as an element of the complete space. -/
theorem push_space (hS : Measurable S) (hac : μ.map S ≪ ν)
    (hM : AEStronglyMeasurable M μ) (hB : Integrable B μ)
    (h : ∀ᵐ z ∂μ, W.envelope (S z) (M z) ≤ B z) :
    ∃ u : W.Space ν E m, Tests μ S M ν (coeff u) ∧ ‖u‖ ≤ ∫ z, B z ∂μ := by
  obtain ⟨G,hG,ht,_,hb⟩ := push hS hac hM hB h
  have hn : 0 ≤ ∫ z, B z ∂μ := integral_nonneg_of_ae (h.mono fun _ hz =>
    (W.envelope_nonneg _ _).trans hz)
  refine ⟨hG.toSpace, Tests.congr ht (coeff_toSpace hG).symm, ?_⟩
  rw [← norm_toSpace hG] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp hb

/-- Comparing individually constructed outputs uses only a difference
estimate before frequency summation. This covers variations of the
cutoff, the scale and any of the graph inputs. -/
theorem norm_sub_le_of_push (hS : Measurable S) (hac : μ.map S ≪ ν)
    (hM : Integrable M μ) (hN : Integrable N μ)
    {u v : W.Space ν E m} (hu : Tests μ S M ν (coeff u)) (hv : Tests μ S N ν (coeff v))
    (hB : Integrable B μ)
    (h : ∀ᵐ z ∂μ, W.envelope (S z) (M z - N z) ≤ B z) :
    ‖u-v‖ ≤ ∫ z, B z ∂μ := by
  obtain ⟨w,hw,hb⟩ := push_space hS hac (hM.sub hN).1 hB h
  have ht := (Tests.sub hS hu hv hM hN (finite_coeff u).integrable
    (finite_coeff v).integrable).congr (coeff_sub u v).symm
  have he : u-v = w := eq_of_coeff_ae (ht.unique hw (finite_coeff _).integrable
    (finite_coeff _).integrable)
  rw [he]
  exact hb

end Weights
end GsqgSingular.Horizontal
