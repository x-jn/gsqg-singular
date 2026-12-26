/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothSigned

@[expose] public section

/-!
# Sharp iteration estimate for the sum and difference kernels

The input is an arbitrary complex L² function for the upper profile.
At each step the sign and frequency are independent. A smooth family
of vertical multipliers with a parameter in a compact set may be
inserted after each integral. The output is a representative on I
with the bound in the stronger jet norm on both intervals.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band

variable {ε q R : ℝ} {φ : ℝ → ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Set P} {a : P → ℝ → ℂ} {m n : ℕ}

theorem sharp_signed_gain (s : Scales q R ε) (h : Bump ε φ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (hc : IsCompact K)
    (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ → P) (k d : ℕ → ℝ),
      (∀ i < n, p i ∈ K) → (∀ i < n, 0 ≤ k i) → (∀ i, |d i| = 1) →
      ∀ f : Lp ℂ 2 (density φ),
      (∀ i < n, ∀ᵐ z ∂density φ,
        Integrable (signedRow q (k i) (d i) (signedChain (density φ) a q p k d f i) z)
          (density φ)) ∧
      ∃ g : ℝ → ℂ, (signedChain (density φ) a q p k d f n =ᵐ[density φ] g) ∧
        ContDiff ℝ m g ∧ JetBound ε g m (D*‖f‖) := by
  obtain ⟨D,hD,hd⟩ := sharp_graph_gain_local s h (upperExtension_smooth ha)
    (hc.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))) hn
  refine ⟨D*2,by positivity,?_⟩
  intro p k d hp hk hδ f
  obtain ⟨F,hf,hF⟩ := fold_graph s h.profile (hδ 0) f
  obtain ⟨hi,g,hg,hg',hb⟩ := hd (extensionIndex p d) k
    (fun i ht => extensionIndex_mem (hp i ht) hδ) hk F
  have he (i : ℕ) (hi' : i ≤ n) := Paired.chain (a := a) (n := i) s h p k d hδ hf
    (fun j hj => hi j (hj.trans_le hi'))
  refine ⟨?_,g,?_,hg',hb.weaken ?_⟩
  · intro i hi'
    filter_upwards [h.profile.strip,h.strip_ae.mpr (ae_restrict_of_ae (hi i hi'))] with z hz hi''
    exact ((he i hi'.le).integral s h.profile hz hi'').1
  · filter_upwards [he n le_rfl,(ae_add_measure_iff.mp hg).1] with z hz hz'
    exact hz.1.symm.trans hz'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hF hD.le

theorem sharp_T_gain (s : Scales q R ε) (h : Bump ε φ)
    (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k d : ℕ → ℝ),
      (∀ i < n, 0 ≤ k i) → (∀ i, |d i| = 1) → ∀ f : Lp ℂ 2 (density φ),
        ∃ g : ℝ → ℂ,
          (signedChain (density φ) (fun (_ : ℝ) _ => 1) q (fun _ => 0) k d f n
            =ᵐ[density φ] g) ∧ ContDiff ℝ m g ∧ JetBound ε g m (D*‖f‖) := by
  obtain ⟨D,hD,hd⟩ := sharp_signed_gain s h
    (a := fun (_ : ℝ) _ => 1) contDiff_const (isCompact_singleton (x := (0:ℝ))) hn
  exact ⟨D,hD,fun k d hk hδ f => (hd (fun _ => 0) k d (fun _ _ => rfl) hk hδ f).2⟩

end GsqgSingular.Band
