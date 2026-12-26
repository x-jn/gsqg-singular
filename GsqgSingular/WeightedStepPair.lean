/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PropagatorClock
public import GsqgSingular.PropagatorMass
public import GsqgSingular.HyperplaneFullPath

@[expose] public section

/-!
# Full complex horizontal modes and the weighted energy

The input to each real equation is the corresponding quadrature of
i N. The horizontal multiplier λ k is applied after this conversion.
The factor √2 in vFactor is precisely the change of norm on the two
bands for graphEquiv.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane
open Band (Scales Profile)
open scoped Real

variable {ν : Measure ℝ} {q R ε a u δ k t : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)
    {M : ℕ} {N X : ℝ → FullGraph ν} {w : Schedule a 0 δ}

/-- The two real copies in the full complex graph. -/
inductive Side
  | first
  | second

def Side.proj : Side → Pair (Graph ν) →L[ℝ] Graph ν
  | .first => copy₁
  | .second => copy₂

theorem Side.le (d : Side) (x : Pair (Graph ν)) : ‖d.proj x‖ ≤ ‖x‖ := by
  cases d
  · exact WithLp.norm_fst_le _ x
  · exact WithLp.norm_snd_le _ x

/-- One real potential input after rotation through i. -/
def part (d : Side) (N : ℝ → FullGraph ν) (r : ℝ) :=
  d.proj ((graphEquiv σ p).symm (Complex.I • N r))

theorem part_integrable (d : Side) (hN : IntervalIntegrable N volume a 0) :
    IntervalIntegrable (part σ p d N) volume a 0 :=
  integrable_map_time d.proj
    (integrable_map_time (graphEquiv σ p).symm.toContinuousLinearMap (hN.smul Complex.I))

theorem part_norm (d : Side) (N : ℝ → FullGraph ν) (r : ℝ) :
    √2 * ‖part σ p d N r‖ ≤ ‖N r‖ := by
  refine (mul_le_mul_of_nonneg_left (d.le _) (Real.sqrt_nonneg 2)).trans_eq ?_
  rw [← graphEquiv_norm σ p, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
    Complex.norm_I, one_mul]

theorem part_forcing (d : Side) (w : Schedule a 0 δ) (k : ℝ) (N : ℝ → FullGraph ν) :
    (fun r => d.proj (w.asEnergy σ p k N r)) =
      fun r => (w.lam r*k) • part σ p d N r := by
  funext r
  rw [Schedule.asEnergy, Schedule.graphForcing, mul_comm Complex.I, ← Complex.real_smul,
    smul_assoc, map_smul, map_smul]
  rfl

/-- The complex solution pulled back to both real coordinates.
Its unscaled norm in this representation is τ/√2. -/
def pairPath (X : ℝ → FullGraph ν) (r : ℝ) :=
  (graphEquiv σ p).symm (X r)

theorem pairPath_norm (X : ℝ → FullGraph ν) (r : ℝ) :
    √2 * ‖pairPath σ p X r‖ = ‖X r‖ := by
  rw [pairPath, ← graphEquiv_norm σ p, ContinuousLinearEquiv.apply_symm_apply]

theorem part_bound {ρ : ℝ → ℝ} {D : ℝ → ℝ} {I : Set ℝ} (d : Side)
    (h : ∀ᵐ r ∂volume.restrict I, Real.exp (ρ r*k) * (1+|k|)^M * ‖N r‖ ≤ D r) :
    ∀ᵐ r ∂volume.restrict I, Real.exp (ρ r*k) * (1+|k|)^M *
      (√2 * ‖part σ p d N r‖) ≤ D r := by
  filter_upwards [h] with r hr
  exact (mul_le_mul_of_nonneg_left (part_norm σ p d N r) (by positivity)).trans hr

theorem vSup_eq_on {B : Type*} [NormedAddCommGroup B] {x y : ℝ → B}
    (h : EqOn x y (Icc u 0)) (ρ v : ℝ → ℝ) (M : ℕ) (k : ℝ) :
    vSup u ρ v M k x = vSup u ρ v M k y := by
  unfold vSup
  congr 1
  apply Set.image_congr
  intro r hr
  rw [h hr]

/-- The upper bound is the sum of the two real bounds. Continuity of
the unweighted paths ensures the suprema are taken over bounded sets. -/
theorem pair_bound {Y : ℝ → Pair (Graph ν)} {ρ v : ℝ → ℝ} {B : ℝ}
    (hu : u ≤ 0) (hρ : ContinuousOn ρ (Icc u 0)) (hv : MonotoneOn v (Icc u 0))
    (hv₀ : 0 < v u) (hY : ContinuousOn Y (Icc u 0))
    (hb : ∀ d : Side, vSup u ρ v M k (fun r => d.proj (Y r)) ≤ B) :
    0 ≤ vSup u ρ v M k Y ∧ vSup u ρ v M k Y ≤ 2 * B := by
  have hvt (t : ℝ) (ht : t ∈ Icc u 0) := hv₀.trans_le (hv (left_mem_Icc.mpr hu) ht ht.1)
  refine vSup_bounds hu hvt ?_
  intro t ht
  have h (d : Side) : Real.exp (ρ t*k) * vFactor M k * ‖d.proj (Y t)‖ ≤ B * v t :=
    (le_vSup (M := M) ht hv hv₀ hρ (d.proj.continuous.comp_continuousOn hY) k).trans
      (mul_le_mul_of_nonneg_right (hb d) (hvt t ht).le)
  refine (mul_le_mul_of_nonneg_left (pair_le_sum (Y t))
    (mul_nonneg (Real.exp_pos _).le (vFactor_nonneg M k))).trans ?_
  rw [mul_add, two_mul B, add_mul]
  exact add_le_add (h .first) (h .second)

/-- Recover the actual full-graph numerator, with the exact √2 and
the earlier absolute-value convention on the horizontal mode. -/
theorem energy_at {ρ v : ℝ → ℝ}
    (ht : t ∈ Icc u 0) (hρ : ContinuousOn ρ (Icc u 0)) (hv : MonotoneOn v (Icc u 0))
    (hv₀ : 0 < v u) (hX : ContinuousOn X (Icc u 0)) (M : ℕ) (k : ℝ) :
    Real.exp (ρ t*k) * (1+|k|)^M * ‖X t‖ ≤
      vSup u ρ v M k (pairPath σ p X) * v t := by
  have he : ContinuousOn (pairPath σ p X) (Icc u 0) :=
    (graphEquiv σ p).symm.continuous.comp_continuousOn hX
  rw [← pairPath_norm σ p X t,← mul_assoc, mul_assoc (Real.exp _)]
  exact le_vSup ht hv hv₀ hρ he k

variable [IsProbabilityMeasure ν]

theorem part_solves (d : Side) (hk : 0 ≤ k) {x : FullGraph ν}
    (h : w.GraphSolution q k N a x X) :
    Propagator.Solves (w.evolution σ p hk).A (fun r => (w.lam r*k) • part σ p d N r)
      a 0 a (d.proj ((graphEquiv σ p).symm x)) (fun r => d.proj (pairPath σ p X r)) := by
  have he := w.graph_to_solve σ p hk h
  let S := w.evolution σ p hk
  rw [show S.complexified.A = S.doubled from funext S.complexified_A] at he
  rw [← part_forcing σ p d w k N]
  cases d
  · exact (Evolution.components he).1
  · exact (Evolution.components he).2

/-- High modes have zero initial graph. Each coordinate agrees with
the real Duhamel solution driven by its own part of the source. -/
theorem high_parts (d : Side) (hk : 0 ≤ k) (ha : a ≤ 0)
    (hN : IntervalIntegrable N volume a 0) (h : w.GraphSolution q k N a 0 X) :
    EqOn (fun r => d.proj (pairPath σ p X r))
      (highPath σ p w hk ha (part_integrable σ p d hN)) (Icc a 0) := by
  have he := part_solves σ p d hk h
  rw [map_zero,map_zero] at he
  exact solves_unique (w.evolution σ p hk).contA (scaled_integrable w k ha
    (part_integrable σ p d hN)) (left_mem_Icc.mpr ha) he (highPath_solves σ p w hk ha _)

variable {L μ l η r₀ e : ℝ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

/-- Low modes use the same window and the same switch in both
quadratures. This equality applies only through the actual interval. -/
theorem low_parts (v : Window ν q R L μ l k η r₀ e w P Y) (d : Side)
    (hN : IntervalIntegrable N volume a 0) :
    EqOn (fun r => d.proj (pairPath σ p (v.fullPath σ p hN) r))
      (v.path σ p (scaled_integrable w k (v.join.1.trans v.join.2)
        (part_integrable σ p d hN))) (Icc a 0) := by
  intro r hr
  let hF := w.asEnergy_integrable σ p (v.join.1.trans v.join.2) k hN
  have he : d.proj (v.pathDouble σ p hF r) =
      v.path σ p (integrable_map_time d.proj hF) r := by
    cases d
    · exact (v.pathDouble_parts σ p hF hr).1
    · exact (v.pathDouble_parts σ p hF hr).2
  change d.proj ((graphEquiv σ p).symm (graphEquiv σ p (v.pathDouble σ p hF r))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, he]
  have hp {F G : ℝ → Graph ν} (hF : IntervalIntegrable F volume a 0)
      (hG : IntervalIntegrable G volume a 0) (he : F = G) :
      v.path σ p hF r = v.path σ p hG r := by subst G; rfl
  exact hp _ _ (part_forcing σ p d w k N)

omit [IsProbabilityMeasure ν] in
theorem moving_pair {ρ v : ℝ → ℝ} {B : ℝ}
    (hu : u ≤ a) (ha : a ≤ 0) (hρ : ContinuousOn ρ (Icc u 0))
    (hv : MonotoneOn v (Icc u 0)) (hv₀ : 0 < v u)
    (hX : ContinuousOn X (Icc a 0))
    (hparts : ∀ d : Side, ∃ x : ℝ → Graph ν,
      EqOn (fun r => d.proj (pairPath σ p X r)) x (Icc a 0) ∧
      vSup u ρ v M k (extendLeft a x) ≤ B) :
    0 ≤ vSup u ρ v M k (extendLeft a (pairPath σ p X)) ∧
      vSup u ρ v M k (extendLeft a (pairPath σ p X)) ≤ 2 * B := by
  have hc : ContinuousOn (pairPath σ p X) (Icc a 0) :=
    (graphEquiv σ p).symm.continuous.comp_continuousOn hX
  refine pair_bound (hu.trans ha) hρ hv hv₀ (extendLeft_continuousOn hc) ?_
  intro d
  obtain ⟨x,he,hb⟩ := hparts d
  refine (vSup_eq_on ?_ ρ v M k).trans_le hb
  intro r hr
  exact he (show max a r ∈ Icc a 0 from ⟨le_max_left _ _,max_le ha hr.2⟩)

omit [IsProbabilityMeasure ν] in
theorem first_pair {ρ : ℝ → ℝ} {B r₀ : ℝ}
    (ha : a ≤ 0) (hρ : ContinuousOn ρ (Icc a 0)) (hr : 0 < r₀)
    (hX : ContinuousOn X (Icc a 0))
    (hparts : ∀ d : Side, ∃ x : ℝ → Graph ν,
      EqOn (fun r => d.proj (pairPath σ p X r)) x (Icc a 0) ∧
      vSup a ρ (fun _ => r₀) M k x ≤ B) :
    0 ≤ vSup a ρ (fun _ => r₀) M k (pairPath σ p X) ∧
      vSup a ρ (fun _ => r₀) M k (pairPath σ p X) ≤ 2 * B := by
  refine pair_bound ha hρ (fun _ _ _ _ _ => le_rfl) hr
    ((graphEquiv σ p).symm.continuous.comp_continuousOn hX) ?_
  intro d
  obtain ⟨x,he,hb⟩ := hparts d
  exact (vSup_eq_on he _ _ M k).trans_le hb

end GsqgSingular.WeightedStep
