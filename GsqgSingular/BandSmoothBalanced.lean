/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothScaleBounds

@[expose] public section

/-! # Uniform regularity of the balanced mode on the closed active band -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ComplexConjugate InnerProductSpace ContDiff
namespace GsqgSingular.Band
open Smooth

variable {q R ε k B : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem balanced_regular (s : Scales q R ε) (h : Bump ε φ) :
    ∃ D : ℕ → ℝ, ∀ k B : ℝ, 0 < k → 0 ≤ B → k ≤ kc (density φ) q B →
      ∃ g : ℝ → ℂ, (g =ᵐ[both (density φ)] balanced s h.profile k B) ∧
        ContDiff ℝ ∞ g ∧ ∀ n : ℕ, ∀ z, ‖iteratedDeriv n g z‖ ≤ D n := by
  obtain ⟨ha,hb⟩ := coupling_family s h (parameterSet q R)
  obtain ⟨D,hD⟩ := coupled_regular (ha.scalar h) (hb.scalar h) ha hb
    (parameterSet_compact q R) s.exponent (balancedMass q R)
  refine ⟨D,?_⟩
  intro k B hk hB hc
  have hi : MemLp (balanced s h.profile k B) 2 (both (density φ)) :=
    parity_memLp s h.profile _ _
  have h₁ := balanced_fixed s h hk hB hc
  have h₂ := h.scalar_coupled s.thin h₁
  have h₃ := (h.scalarWave_mass s.thin hi).trans (balanced_mass s h.profile hk hB hc)
  obtain ⟨g,hg,hd⟩ := hD _ (parameterSet_mem s h.profile hk hB hc) k hk _
    (h.scalarWave_integrable s.thin hi) h₃ h₂
  refine ⟨g,EventuallyEq.trans ?_ h₁.symm,hd⟩
  exact (h.graph_ae s.thin).mpr (hg.mono fun _ hz _ => hz)

theorem component_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) {g : ℝ → ℂ} (hd : ContDiff ℝ ∞ g) (n : ℕ) :
    iteratedDeriv n (L ∘ g) = L ∘ iteratedDeriv n g := by
  induction n with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    have h := hd.differentiable_iteratedDeriv n (by simp)
    exact funext fun z => (L.hasFDerivAt.comp_hasDerivAt z (h z).hasDerivAt).deriv

theorem component_estimate (L : ℂ →L[ℝ] ℝ) (hl : ∀ z, ‖L z‖ ≤ ‖z‖)
    {g : ℝ → ℂ} {D : ℕ → ℝ} (hd : ContDiff ℝ ∞ g)
    (hb : ∀ n : ℕ, ∀ z, ‖iteratedDeriv n g z‖ ≤ D n) {u : ℝ} (hu : 0 ≤ u) (n : ℕ)
    (z : ℝ) : ‖iteratedDeriv n (u • (L ∘ g)) z‖ ≤ D n * u := by
  have h : ContDiff ℝ ∞ (L ∘ g) := L.contDiff.comp hd
  rw [iteratedDeriv_const_smul (h.of_le (by simp : (n:ℕ∞ω) ≤ ∞)).contDiffAt,
    norm_smul,Real.norm_of_nonneg hu,component_iterated L hd,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hl _).trans (hb _ _)) hu

def longitudinal (q k B : ℝ) (g : ℝ → ℂ) : ℝ → ℝ :=
  √(omegaBand q k B) • (Complex.reCLM ∘ g)

def transverse (q k B : ℝ) (g : ℝ → ℂ) : ℝ → ℝ :=
  (√(omegaBand q k B))⁻¹ • (Complex.imCLM ∘ g)

theorem balanced_components (s : Scales q R ε) (h : Bump ε φ)
    (hk : 0 < k) (hB : 0 ≤ B) {g : ℝ → ℂ}
    (hg : g =ᵐ[both (density φ)] balanced s h.profile k B) :
    (longitudinal q k B g =ᵐ[density φ] phaseXi s h.profile (k,B)) ∧
      transverse q k B g =ᵐ[density φ] phaseEta s h.profile (k,B) := by
  have hw := sqrt_pos.mpr (omegaBand_pos s hk hB)
  let d := √(omegaBand q k B)
  let x := phaseXi s h.profile (k,B)
  let y := phaseEta s h.profile (k,B)
  unfold Filter.EventuallyEq
  rw [← eventually_and]
  filter_upwards [h.profile.strip,(ae_add_measure_iff.mp hg).1,
    Lp.coeFn_smul d⁻¹ x,Lp.coeFn_smul d y] with z hz hg' hx hy
  change g z = parity (d⁻¹ • x) (d • y) z at hg'
  rw [parity_pos _ _ (by linarith [(s.point hz).1]),hx,hy,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at hg'
  change d * (g z).re = x z ∧ d⁻¹ * (g z).im = y z
  have hd : 0 < d := hw
  simp [hg',mul_inv_cancel_left₀ hd.ne',inv_mul_cancel_left₀ hd.ne']

end GsqgSingular.Band
