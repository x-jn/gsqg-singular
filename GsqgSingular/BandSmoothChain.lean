/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothRestore
public import GsqgSingular.BandSmoothScalarCost
public import GsqgSingular.BandSmoothPointwise

@[expose] public section

/-!
# Iteration on the actual two-strip graph

Each factor is the signed graph integral followed by multiplication.
The initial input lives in the weighted graph space. All row integrals
are absolutely convergent almost everywhere on the line.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band
open Hyperplane Smooth

variable {ε q R : ℝ} {φ : ℝ → ℝ}
  {P : Type*}
  {K : Set P} {a : P → ℝ → ℂ}

def graphChain (φ : ℝ → ℝ) (a : P → ℝ → ℂ) (q : ℝ)
    (p : ℕ → P) (k : ℕ → ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => fun z => a (p n) z *
      ∫ u, graphRow q (k n) (graphChain φ a q p k f n) z u ∂both (density φ)

theorem Bump.graphChain_succ (h : Bump ε φ) (hε : ε ≤ 1/10) (a : P → ℝ → ℂ)
    (q : ℝ) (p : ℕ → P) (k : ℕ → ℝ) (f : ℝ → ℂ) (n : ℕ) :
    graphChain φ a q p k f (n+1) = fun z => a (p n) z *
      potential q (k n) (scalarWave φ (graphChain φ a q p k f n)) z := by
  funext z
  simp only [graphChain]
  rw [h.graph_integral hε,potential]
  exact congrArg (a (p n) z * ·) (integral_congr_ae
    (Eventually.of_forall (h.row_identity hε q _ _ z)))

theorem Bump.graphChain_scalar (h : Bump ε φ) (hε : ε ≤ 1/10) (a : P → ℝ → ℂ)
    (q : ℝ) (p : ℕ → P) (k : ℕ → ℝ) (f : ℝ → ℂ) (n : ℕ) :
    scalarWave φ (graphChain φ a q p k f n) =
      chain (fun u => scalarWave φ (a u)) q p k (scalarWave φ f) n := by
  induction n with
  | zero => rw [graphChain,chain]
  | succ n ih =>
    rw [chain,h.graphChain_succ hε,ih]
    funext z
    simp only [scalarWave,Complex.real_smul,mul_assoc]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem Bump.graphChain_rows (h : Bump ε φ) (s : Scales q R ε)
    (ha : Family K a) (hc : IsCompact K)
    (p : ℕ → P) (k : ℕ → ℝ) (f : FullGraph (density φ)) {n : ℕ}
    (hp : ∀ i < n, p i ∈ K) (hk : ∀ i < n, 0 ≤ k i) :
    ∀ i < n, ∀ᵐ z, Integrable (graphRow q (k i) (graphChain φ a q p k f i) z)
      (both (density φ)) := by
  intro i hi
  obtain ⟨A,_,hb⟩ := h.scalar_cost s.thin
  have hf := h.scalarWave_integrable s.thin (Lp.memLp f)
  have h₁ := Moment.initial (by norm_num : (-1:ℝ) < -(1:ℝ)/2) hf
    (h.scalarWave_memLp s.thin (Lp.memLp f)) (hb f).1 (hb f).2
  obtain ⟨_,_,he⟩ := (ha.scalar h).chain_moment hc s.exponent (-1) i
  have h₂ := (he p k (fun j hj => hp j (hj.trans hi))
    (fun j hj => hk j (hj.trans hi)) _ _ h₁).integrable
  rw [← h.graphChain_scalar s.thin] at h₂
  filter_upwards [potential_rows s.exponent (hk i hi) h₂] with z hz
  rw [h.graph_integrable s.thin]
  exact hz.congr (Eventually.of_forall fun u => (h.row_identity s.thin q _ _ z u).symm)

theorem sharp_graph_gain (s : Scales q R ε) (h : Bump ε φ)
    (ha : Family K a) (hc : IsCompact K) {m n : ℕ}
    (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ → P) (k : ℕ → ℝ),
      (∀ i < n, p i ∈ K) → (∀ i < n, 0 ≤ k i) → ∀ f : FullGraph (density φ),
      (∀ i < n, ∀ᵐ z, Integrable (graphRow q (k i) (graphChain φ a q p k f i) z)
        (both (density φ))) ∧
      ∃ g : ℝ → ℂ, (graphChain φ a q p k f n =ᵐ[volume] g) ∧
        (graphChain φ a q p k f n =ᵐ[both (density φ)] g) ∧
        ContDiff ℝ m g ∧ ∀ j ≤ m, ∀ z, ‖iteratedDeriv j g z‖ ≤ D * ‖f‖ := by
  cases n with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith [Nat.cast_nonneg (α := ℝ) m]
  | succ n =>
    let r := (m:ℝ) - (↑n+1)*(1-q)
    have hr : r < -(1:ℝ)/2 := by unfold r; rw [Nat.cast_succ] at hn; linarith
    obtain ⟨A,hA,hf⟩ := h.scalar_cost s.thin
    obtain ⟨B,hB,hb⟩ := (ha.scalar h).chain_moment hc s.exponent r n
    obtain ⟨M,hM,hm⟩ := ha.moment_gain hc s.exponent (r+n*(1-q))
    let D := (2*π)^m * (M*(B*(startCost r hr*A)))
    have hs : 0 ≤ startCost r hr := by unfold startCost; positivity
    have hD : 0 ≤ D := by unfold D; positivity
    refine ⟨D+1,by positivity,?_⟩
    intro p k hp hk f
    obtain ⟨h₁,h₂⟩ := hf f
    have hd := Moment.initial hr (h.scalarWave_integrable s.thin (Lp.memLp f))
      (h.scalarWave_memLp s.thin (Lp.memLp f)) h₁ h₂
    have hi := hb p k (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => hk i (Nat.lt_succ_of_lt hi)) _ _ hd
    rw [← h.graphChain_scalar s.thin] at hi
    have he := hm _ (hp n (Nat.lt_succ_self _)) _ (hk n (Nat.lt_succ_self _)) _ _ hi
    rw [show r + (n:ℝ)*(1-q) + (1-q) = m by unfold r; ring,
      ← h.graphChain_succ s.thin] at he
    obtain ⟨he',hg,hb'⟩ := he.restore
    refine ⟨h.graphChain_rows s ha hc p k f hp hk,_,he',
      (h.graph_ae s.thin).mpr (he'.mono fun _ hz _ => hz),hg,?_⟩
    intro j hj z
    apply (hb' j hj z).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show (0:ℝ) ≤ 1 by norm_num) : D ≤ D + 1) (norm_nonneg _))
    unfold D
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [two_le_pi] : 1 ≤ 2 * π) hj) (by positivity)

end GsqgSingular.Band
