module

public import GsqgSingular.HyperplaneFullPath
public import GsqgSingular.HyperplaneNormalGraph

@[expose] public section

/-!
# The high and very low frequencies in graph coordinates

The operator norm of the full complex propagator is exactly the real
propagator norm. At the other end of the spectrum the early bound
retains the factor k from the horizontal derivative of the source.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {a e t δ r u k : ℝ}
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem transfer_flow {A : ℝ → E →L[ℝ] E} {B : ℝ → V →L[ℝ] V}
    (hA : ContinuousOn A (Icc a t)) (hB : ContinuousOn B (Icc a t))
    (ι : E →L[ℝ] V) (hc : ∀ v ∈ Icc a t, ∀ x, ι (A v x) = B v (ι x))
    (hr : r ∈ Icc a t) (hu : u ∈ Icc a t) (x : E) :
    flow hB r u (ι x) = ι (flow hA r u x) := by
  have h := intertwine ι hc (flow_solves hA hr x)
  simp only [map_zero] at h
  exact solves_unique hB intervalIntegrable_const hr (flow_solves hB hr _) h hu

section Double

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem Evolution.double_flow (S : Evolution U a t δ) (hr : r ∈ Icc a t) (hu : u ∈ Icc a t)
    (x : Pair U) : flow S.contDouble r u x = block (flow S.contA r u) (flow S.contA r u) x := by
  have h₁ := transfer_flow S.contDouble S.contA copy₁ (fun _ _ _ => rfl) hr hu x
  have h₂ := transfer_flow S.contDouble S.contA copy₂ (fun _ _ _ => rfl) hr hu x
  exact congrArg (WithLp.toLp 2) (show (flow S.contDouble r u x).ofLp = _ from
    Prod.ext h₁.symm h₂.symm)

end Double

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}

namespace Schedule

variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)

theorem graph_flow (hr : r ∈ Icc a t) (hu : u ∈ Icc a t) (x : Pair (Graph ν)) :
    let hA := (w.evolution s p hk).contA
    flow (w.graphField_continuousOn s p hk) r u (graphEquiv s p x) =
      graphEquiv s p (block (flow hA r u) (flow hA r u) x) := by
  let S := w.evolution s p hk
  have hc : ∀ v ∈ Icc a t, ∀ y, graphEquiv s p (S.doubled v y) =
      w.graphField s p k v (graphEquiv s p y) := by
    intro v _ y
    rw [← S.complexified_A]
    exact w.graph_intertwine s p hk v y
  have h := transfer_flow S.contDouble (w.graphField_continuousOn s p hk)
    (graphEquiv s p).toContinuousLinearMap hc hr hu x
  rw [S.double_flow hr hu] at h
  exact h

theorem graph_flow_norm (hr : r ∈ Icc a t) (hu : u ∈ Icc a t) :
    ‖flow (w.graphField_continuousOn s p hk) r u‖ =
      ‖flow (w.evolution s p hk).contA r u‖ := by
  let A := flow (w.evolution s p hk).contA r u
  let B := flow (w.graphField_continuousOn s p hk) r u
  have hs : 0 < Real.sqrt 2 := by positivity
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro y
    obtain ⟨x,rfl⟩ := (graphEquiv s p).surjective y
    rw [w.graph_flow s p hk hr hu,graphEquiv_norm,graphEquiv_norm,mul_left_comm ‖A‖]
    exact mul_le_mul_of_nonneg_left ((block A A).le_of_opNorm_le
      (block_norm le_rfl le_rfl) x) hs.le
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    have h := B.le_opNorm (graphMap s p x)
    have he : B (graphMap s p x) = graphMap s p (A x) :=
      transfer_flow (w.evolution s p hk).contA (w.graphField_continuousOn s p hk)
        (graphMap s p) (fun v _ => w.real_intertwine s p hk v) hr hu x
    rw [he,graphMap_norm,graphMap_norm,mul_left_comm ‖B‖] at h
    exact le_of_mul_le_mul_left h hs

end Schedule

theorem high_full (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {a e t δ k : ℝ} (w : Schedule a t δ)
      (hk : 0 ≤ k), 7 / 2 < k → 3 / 4 * Band.kc ν q 0 ≤ w.lam t →
      e ∈ Icc a t → w.shear a ≤ scaleQ L ^ n → w.shear e ≤ 1 →
      (∀ r ∈ Icc a t, ∀ u ∈ Icc r t,
        ‖flow (w.graphField_continuousOn s p hk) r u‖ ≤ scaleQ L ^ (n+1)) ∧
      (∀ r ∈ Icc e t, ∀ u ∈ Icc r t, ‖flow (w.graphField_continuousOn s p hk) r u‖ ≤ C) := by
  obtain ⟨C,hC,h⟩ := high_large s p n
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL
  intro a e t δ k w hk h₁ h₂ he ha ht
  obtain ⟨hi,hj⟩ := hL w hk h₁ h₂ he ha ht
  constructor
  · intro r hr u hu
    rw [w.graph_flow_norm s p hk hr (Icc_subset_Icc_left hr.1 hu)]
    exact hi r hr u hu
  · intro r hr u hu
    have hr' := Icc_subset_Icc_left he.1 hr
    rw [w.graph_flow_norm s p hk hr' (Icc_subset_Icc_left hr'.1 hu)]
    exact hj r hr u hu

theorem tiny_full (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ I : ℝ} {w : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} {N : ℝ → FullGraph ν}
        (v : Window ν q R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        k ≤ Q⁻¹ → t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hN : IntervalIntegrable N volume a t, 0 ≤ I →
          (∀ᵐ r, r ∈ Icc a e → ‖N r‖ ≤ I) →
          ∀ r ∈ Icc a e,
            ‖v.fullPath s p hN r‖ ≤ 2 * Real.sqrt 2 * Q ^ (31*n+200) * k * I := by
  filter_upwards [tiny_large s p n] with L ht
  intro Q a e t l k r₀ I w P Y N v hk hlen hw hN hi hI r hr
  have hq : 0 < Q := scaleQ_pos L
  let F := w.asEnergy s p k N
  have hF : IntervalIntegrable F volume a t :=
    w.asEnergy_integrable s p (v.join.1.trans v.join.2) k hN
  have hb : ∀ᵐ u, u ∈ Icc a e → ‖F u‖ ≤ k * (Q ^ n * I) := by
    filter_upwards [hI] with u hu
    intro hu'
    have hs := Icc_subset_Icc_right v.join.2 hu'
    have h₀ := w.lam_nonneg _ hs
    have h₁ := (le_add_of_nonneg_right (w.shear_nonneg _ hs)).trans (hw _ hs)
    refine (asEnergy_le s p w k N u).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₀ v.freq.1.le),
      mul_comm (w.lam u),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ (hu hu') (norm_nonneg _) (by positivity))
      v.freq.1.le
  have hu (U : Pair (Graph ν) →L[ℝ] Graph ν) (hU : ∀ x, ‖U x‖ ≤ ‖x‖) :
      ‖v.path s p (integrable_map_time U hF) r‖ ≤ Q ^ (30*n+200) * k * (Q ^ n * I) := by
    refine ht v hk hlen hw _ (by positivity) ?_ r hr
    filter_upwards [hb] with u hu hu'
    exact (hU _).trans (hu hu')
  have hd := pair_le_sum (v.pathDouble s p hF r)
  obtain ⟨hx,hy⟩ := v.pathDouble_parts s p hF (Icc_subset_Icc_right v.join.2 hr)
  rw [hx,hy] at hd
  have h := hd.trans (add_le_add (hu copy₁ (fun x => WithLp.norm_fst_le _ x))
    (hu copy₂ (fun x => WithLp.norm_snd_le _ x)))
  rw [Window.fullPath,graphEquiv_norm,show 31*n+200 = (30*n+200)+n by omega,pow_add]
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by ring)

end GsqgSingular.Hyperplane
