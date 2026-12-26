/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothChain
public import GsqgSingular.BandSmoothCoef

@[expose] public section

/-!
# Iterated graph estimate for multipliers without support restrictions

The family parameter ranges over a compact set and the multipliers
are jointly smooth. To estimate the restrictions, first multiply each
coefficient by one fixed smooth cutoff which equals one on the strip.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band
open Hyperplane Smooth Horizontal.VerticalJet

variable {ε q R : ℝ} {φ : ℝ → ℝ}
  {P : Type*}
  {K : Set P} {a a' : P → ℝ → ℂ} {m n : ℕ}

theorem graphRow_congr {ν : Measure ℝ} {f g : ℝ → ℂ} (he : f =ᵐ[both ν] g)
    (q k t : ℝ) : graphRow q k f t =ᵐ[both ν] graphRow q k g t := by
  filter_upwards [he] with z hz
  rw [graphRow,graphRow,hz]

theorem Bump.graphChain_congr (h : Bump ε φ) (p : ℕ → P) (k : ℕ → ℝ)
    (ha : ∀ i < n, EqOn (a (p i)) (a' (p i)) (domain ε))
    (f : ℝ → ℂ) (q : ℝ) :
    EqOn (graphChain φ a q p k f n) (graphChain φ a' q p k f n) (domain ε) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    have he := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have he' := h.profile.both_domain.mono (fun _ hz => he hz)
    intro z hz
    simp only [graphChain]
    rw [ha n (Nat.lt_succ_self _) hz,
      integral_congr_ae (graphRow_congr he' q (k n) z)]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem sharp_graph_gain_local (s : Scales q R ε) (h : Bump ε φ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (hc : IsCompact K)
    (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ → P) (k : ℕ → ℝ),
      (∀ i < n, p i ∈ K) → (∀ i < n, 0 ≤ k i) → ∀ f : FullGraph (density φ),
      (∀ i < n, ∀ᵐ z, Integrable (graphRow q (k i) (graphChain φ a q p k f i) z)
        (both (density φ))) ∧
      ∃ g : ℝ → ℂ, (graphChain φ a q p k f n =ᵐ[both (density φ)] g) ∧
        ContDiff ℝ m g ∧ JetBound ε g m (D*‖f‖) := by
  let a' := fun p z => mask z • a p z
  have ha' : Family K a' := by
    refine ⟨(mask.contDiff.comp contDiff_snd).smul ha,
      tsupport mask,mask.hasCompactSupport,fun p _ z hz => ?_⟩
    apply subset_tsupport mask
    exact fun he => hz (by simp [a',he])
  have he (p : P) : EqOn (a p) (a' p) (domain ε) := by
    intro z hz
    have h₁ : mask z = 1 := mask.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact s.domain_abs hz)
    simp only [a',h₁,one_smul]
  obtain ⟨D,hD,hd⟩ := sharp_graph_gain s h ha' hc hn
  refine ⟨(m+1:ℝ)*D,by positivity,?_⟩
  intro p k hp hk f
  obtain ⟨hi,g,_,hg,hg',hb⟩ := hd p k hp hk f
  have he' (i : ℕ) : graphChain φ a q p k f i =ᵐ[both (density φ)]
      graphChain φ a' q p k f i :=
    h.profile.both_domain.mono
      (fun _ hz => h.graphChain_congr p k (fun j _ => he (p j)) f q hz)
  refine ⟨?_,g,(he' n).trans hg,hg',?_⟩
  · intro i hi'
    filter_upwards [hi i hi'] with z hz
    exact hz.congr (graphRow_congr (he' i).symm q (k i) z)
  refine (jet_bound_of_derivatives s hg' (fun _ => D*‖f‖) (fun j hj z _ => hb j hj z)).weaken ?_
  rw [jetSum_const (by positivity),mul_assoc]

theorem sharp_graph_potential (s : Scales q R ε) (h : Bump ε φ)
    (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ → ℝ), (∀ i < n, 0 ≤ k i) →
      ∀ f : FullGraph (density φ), ∃ g : ℝ → ℂ,
        (graphChain φ (fun (_ : ℝ) _ => 1) q (fun _ => 0) k f n =ᵐ[both (density φ)] g) ∧
        ContDiff ℝ m g ∧ JetBound ε g m (D*‖f‖) := by
  obtain ⟨D,hD,hd⟩ := sharp_graph_gain_local s h
    (a := fun (_ : ℝ) _ => 1) contDiff_const (isCompact_singleton (x := (0:ℝ))) hn
  exact ⟨D,hD,fun k hk f => (hd (fun _ => 0) k (fun _ _ => rfl) hk f).2⟩

end GsqgSingular.Band
