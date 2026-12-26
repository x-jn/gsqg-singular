/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothBounded

@[expose] public section

/-!
# Sharp graph estimate with multipliers specified on the closed strips

All bounds are chosen before the multiplier sequence. Before the final
step, every multiplier is paired with the strip density. At the final
step, insert a fixed smooth cutoff, and multiply once in the jet norm.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet Smooth Hyperplane
variable {ε q R : ℝ} {φ : ℝ → ℝ} {P : Type*}

theorem Smooth.bounded_chain (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ)
    (r : ℝ) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : P → ℝ → ℂ) (p : ℕ → P) (k : ℕ → ℝ),
      (∀ i < n, UniformJets ε A (a (p i))) → (∀ i < n, 0 ≤ k i) →
      ∀ (f : ℝ → ℂ) (C : ℝ), Moment (scalarWave φ f) r C →
      (∀ i < n, ∀ᵐ z, Integrable (graphRow q (k i) (graphChain φ a q p k f i) z)
        (both (density φ))) ∧
      Moment (scalarWave φ (graphChain φ a q p k f n)) (r + n*(1-q)) (D*C) := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro a p k _ _ f C hf
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,
      by simpa only [graphChain,Nat.cast_zero,zero_mul,add_zero,one_mul] using hf⟩
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨M,hM,hm⟩ := bounded_moment_gain s h A (r+n*(1-q))
    refine ⟨M*B,mul_nonneg hM hB,?_⟩
    intro a p k hp hk f C hf
    obtain ⟨hi,hd⟩ := hb a p k (fun i e => hp i (Nat.lt_succ_of_lt e))
      (fun i e => hk i (Nat.lt_succ_of_lt e)) f C hf
    constructor
    · intro i e
      rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|he
      · filter_upwards [potential_rows s.exponent (hk i e) hd.integrable] with z hz
        rw [h.graph_integrable s.thin]
        exact hz.congr (Eventually.of_forall fun u => (h.row_identity s.thin q _ _ z u).symm)
      exact hi i he
    have he := hm _ (hp n (Nat.lt_succ_self _)) _ (hk n (Nat.lt_succ_self _)) _ _ hd
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,mul_assoc M B C,h.graphChain_succ s.thin]
    have hid (g u : ℝ → ℂ) :
        scalarWave φ (fun z => g z * u z) = (fun z => scalarWave φ g z * u z) := by
      funext z
      simp only [scalarWave,Complex.real_smul,mul_assoc]
    rw [hid]
    exact he

theorem Smooth.mask_family : Family ({0} : Set ℝ) (fun _ z => (mask z:ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (mask.contDiff.comp contDiff_snd),
    tsupport mask,mask.hasCompactSupport,fun _ _ z hz => ?_⟩
  exact subset_tsupport mask (fun he => hz (by simp [he]))

theorem sharp_graph_jets (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ)
    {m n : ℕ} (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D > 0, ∀ (a : P → ℝ → ℂ) (p : ℕ → P) (k : ℕ → ℝ),
      (∀ i < n, UniformJets ε A (a (p i))) → (∀ i < n, 0 ≤ k i) →
      ∀ f : FullGraph (density φ),
      (∀ i < n, ∀ᵐ z, Integrable (graphRow q (k i) (graphChain φ a q p k f i) z)
        (both (density φ))) ∧
      ∃ v : Jet (domain ε) m, ‖v‖ ≤ D*‖f‖ ∧
        graphChain φ a q p k f n =ᵐ[both (density φ)] value 0 v := by
  cases n with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith [Nat.cast_nonneg (α := ℝ) m]
  | succ n =>
    let r := (m:ℝ) - (↑n+1)*(1-q)
    have hr : r < -(1:ℝ)/2 := by unfold r; rw [Nat.cast_succ] at hn; linarith
    obtain ⟨L,hL,hf⟩ := h.scalar_cost s.thin
    obtain ⟨B,hB,hb⟩ := bounded_chain (P := P) s h A r n
    obtain ⟨M,hM,hm⟩ := mask_family.moment_gain isCompact_singleton s.exponent (r+n*(1-q))
    let D := (2*π)^m * (M*(B*(startCost r hr*L)))
    have hs : 0 ≤ startCost r hr := by unfold startCost; positivity
    have hD : 0 ≤ D := by unfold D; positivity
    let K := (2^(m+1)-1)*A m*(m+1:ℝ)*D
    refine ⟨|K|+1,by positivity,?_⟩
    intro a p k hp hk f
    obtain ⟨h₁,h₂⟩ := hf f
    have hd := Moment.initial hr (h.scalarWave_integrable s.thin (Lp.memLp f))
      (h.scalarWave_memLp s.thin (Lp.memLp f)) h₁ h₂
    obtain ⟨hi,ht⟩ := hb a p k (fun i e => hp i (Nat.lt_succ_of_lt e))
      (fun i e => hk i (Nat.lt_succ_of_lt e)) _ _ hd
    have he := hm 0 rfl _ (hk n (Nat.lt_succ_self _)) _ _ ht
    rw [show r + (n:ℝ)*(1-q) + (1-q) = m by unfold r; ring] at he
    obtain ⟨he',hg,hb'⟩ := he.restore
    have hj := jet_bound_of_derivatives s hg (fun _ => D*‖f‖) (fun j hj z _ => by
      apply (hb' j hj z).trans
      unfold D
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [two_le_pi] : 1 ≤ 2 * π) hj) (by positivity))
    rw [jetSum_const (by positivity)] at hj
    obtain ⟨v,hv,hv'⟩ := (hp n (Nat.lt_succ_self _) m).mul hj
    refine ⟨?_,v,hv.trans ?_,?_⟩
    · intro i e
      rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|hle
      · filter_upwards [potential_rows s.exponent (hk i e) ht.integrable] with z hz
        rw [h.graph_integrable s.thin]
        exact hz.congr (Eventually.of_forall fun u => (h.row_identity s.thin q _ _ z u).symm)
      exact hi i hle
    · have hK := mul_le_mul_of_nonneg_right
        ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg f)
      simpa only [K,mul_assoc] using hK
    rw [h.graphChain_succ s.thin]
    filter_upwards [h.profile.both_domain,
      (h.graph_ae s.thin).mpr (he'.mono fun _ hz _ => hz)] with z hz hz'
    have h₀ : mask z = 1 := mask.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact s.domain_abs hz)
    rw [hv' hz]
    apply congrArg (a (p n) z * ·)
    simpa only [h₀,Complex.ofReal_one,one_mul] using hz'

end GsqgSingular.Band
