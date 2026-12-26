/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMeasured

@[expose] public section

/-!
# Arbitrary horizontal reach of the moving comparison

The scalar estimate already allows each prescribed fixed power of Q.
The common propagator uses that full width independently of the
smaller radius needed for the position of a transported point.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound)
open Causal.Observed (speed speed_solenoidal matrix matrix_speed)
open OldField (Uniform Control Harmonic β₀ β₁ rowVelocity)
set_option maxRecDepth 4096

variable {α b first B c C c' C' S a f v K J A A' D N β κ R : ℝ}
    {ha : 1 < α} {hu : α < 2} {n i : ℕ} {W : ℕ → Schauder.Window}
    {z : Trials W α b first c C} {y : ℕ → Stage b}
    {M : ℝ → Mat} {F : Frame (T b) M} {s ν ξ : ℝ → ℝ}
    {p : Field} {g : Path}

def Spread (ha : 1 < α) (hu : α < 2) (B S N A β : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ)
    (F : Frame (T b) M) (v a f : ℝ) (s ν : ℝ → ℝ) (p : Field) (R : ℝ) : Prop :=
  ∃ (ξ : ℝ → ℝ) (g : Path),
    (∀ t ∈ Icc a S, Harmonic A (ξ t) (g t)) ∧
    (∀ t ∈ Icc a S, |β₁ α (g t)-β| ≤ N*((L b i)⁻¹)^30) ∧
    ∀ U : Velocity, U = speed ha hu.le B (T_pos b) n z i ∨ U = rowVelocity ha hu B n z y i →
      Approximation F U v α a S (L b i) (Q b i) R f N s ν p g

theorem Spread.observed (h : Spread ha hu B S N A' β n z y i F v a f s ν p R)
    (hR : L b i ^ 6 ≤ R) :
    Observed ha hu B S N A' β n z y i F v a f s ν p := by
  obtain ⟨ξ,g,hg,hβ,happ⟩ := h
  refine ⟨ξ,g,hg,hβ,?_⟩
  intro U hU
  have hV := happ _ hU
  exact ⟨fun _ ht _ hx => hV.1 _ ht _ (hx.trans hR),
    fun _ ht _ hx => hV.2 _ ht _ (hx.trans hR)⟩

theorem Spread.growth
    (h : Spread ha hu B S N A' β n z y i F v a f s ν p R) (hR : 0 ≤ R)
    (hF : FrameBounds F (y i).F a (L b i) (Q b i) J f K s ν)
    (hr : Range K (L b i) (Q b i) (Q b (i+1)) (T b))
    (hb : OldField.Shear A p) (hc : Control α D)
    (hp : Coefficients K (β₀ α p) β κ)
    (hs : S ∈ Icc 0 (T b)) (hv : 0 < v) (hN : 0 ≤ N) (hA' : 0 ≤ A')
    (hk : 8 ≤ K) (hJ : J ≤ K) (hk' : 2*N+D*(A+A') ≤ K/8)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y))
    (hm : TailBound n z) (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (hM : EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) :
    CommonGrowth (samples (rowVelocity ha hu B n z y i)
    (speed ha hu.le B (T_pos b) n z i) (narrow F v (L b i) R))
    (y i).F.g 0 S (Q b (i+1)^5) := by
  obtain ⟨ξ,g,hg₀,hβ,happ⟩ := h
  have h₀ := mul_nonneg hc.pos.le hb.nonneg
  have h₁ := mul_nonneg hc.pos.le hA'
  have hk₀ : 4*D*A ≤ K := by linarith only [hk',hN,h₀,h₁]
  have hk₁ : 1+4*N ≤ K := by linarith only [hk,hk',h₀,h₁]
  have hV := happ _ (Or.inl rfl)
  have hU := happ _ (Or.inr rfl)
  refine approximation_growth hU hV hF hr hb hg₀ ha hc hs hv hN hR
    hk hJ hk₀ hk₁ (by linarith only [hk,hk']) hβ hp ?_ ?_ ?_
  · exact fun _ ht => row_solenoidal ha hu B hf hg hm he hi (Icc_subset_Icc_right hs.2 ht)
  · exact fun _ ht => speed_solenoidal ha hu B (T_pos b) n z i (Icc_subset_Icc_right hs.2 ht)
  · intro t ht
    have ht' := Icc_subset_Icc_left hF.entry.1 ht
    exact (hM ht').trans (matrix_speed ha hu.le B (T_pos b) n z i (Icc_subset_Icc_right hs.2 ht'))

end GsqgSingular.OldFlow
end
