/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPaths

@[expose] public section

/-! # Reassembling the jets of a finite matrix product -/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band.Smooth.Paths
open Horizontal Horizontal.VerticalJet

variable {P : Type*} {d n m : ℕ} {ν : Measure ℝ} {E : Set ℝ} [CompactSpace E]

theorem sum_values {ι : Type*} [Fintype ι] (v : ι → Jet E m) (z : ℝ) :
    value 0 (∑ i, v i) z = ∑ i, value 0 (v i) z := by
  by_cases hz : z ∈ E
  · simp only [value,Compactness.rep_of_mem _ hz,map_sum]
    exact map_sum (ContinuousMap.evalCLM ℂ (⟨z,hz⟩ : E))
      (fun i => component E m 0 (v i)) Finset.univ
  simp [value,Compactness.rep,hz]

theorem sum_jets {K : P → ℝ → ℝ → ℂ} {M : P → ℝ → ℂ} {G : P → Prop}
    {C : ℝ} (hC : 0 < C) (d : ℕ)
    (h : ∀ (b : ℕ → P), (∀ l < n, G (b l)) → ∀ x : Lp ℂ 2 ν,
      (∀ l < n, ∀ᵐ t ∂ν, Integrable (fun z => K (b l) t z * single ν K M b x l z) ν) ∧
      ∃ v : Jet E m, ‖v‖ ≤ C * ‖x‖ ∧ single ν K M b x n =ᵐ[ν] value 0 v) :
    ∃ D > 0, ∀ (a : ℕ → Fin d → Fin d → P), (∀ l < n, ∀ i j, G (a l i j)) →
      ∀ f : Fin d → Lp ℂ 2 ν,
      (∀ l < n, ∀ i j, ∀ᵐ t ∂ν, Integrable
        (fun z => K (a l i j) t z * product ν K M a (fun i => f i) l j z) ν) ∧
      ∀ i, ∃ v : Jet E m, ‖v‖ ≤ D * ‖f‖ ∧
        product ν K M a (fun i => f i) n i =ᵐ[ν] value 0 v := by
  classical
  let L := Fintype.card (Index d n)
  refine ⟨(L:ℝ)*C+1,by positivity,?_⟩
  intro a ha f
  obtain ⟨hi,u,b,hb,he⟩ := expansion (ν := ν) (K := K) (M := M) (f := fun i => f i)
    ha (fun b hh i => (h b hh (f i)).1) le_rfl
  refine ⟨hi,fun i => ?_⟩
  choose v hv hv' using fun γ => (h _ (hb i γ) (f (u i γ))).2
  refine ⟨∑ γ, v γ,?_,(he i).trans ?_⟩
  · calc
      _ ≤ ∑ _γ : Index d n, C * ‖f‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ =>
          (hv γ).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hC.le))
      _ = (L:ℝ)*C*‖f‖ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  filter_upwards [ae_all_iff.mpr hv'] with z hz
  rw [sum_values]
  exact Finset.sum_congr rfl fun γ _ => hz γ

end GsqgSingular.Band.Smooth.Paths
