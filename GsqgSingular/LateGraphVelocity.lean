/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphOperator
public import GsqgSingular.LateGraphInverse
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# The undifferentiated right-hand side on the selected band

The indicator is applied to the source, including at zero. At a
nonzero frequency multiplication by the derivative symbol recovers the
exact jet generator and the differentiated potential forcing.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open Propagator (StripProfile signedProfile)
open WeightedStep (extend extend_on)

variable {P : Moving} {ε α Q K C : ℝ} {m : ℕ} {φ : ℝ → ℝ}
  {G : Grid} {E : Set ℝ} [CompactSpace E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (S : Stretch P)

def scalar : C(P.Time,ℂ) :=
  ⟨fun t => (S.lam t:ℂ),Complex.continuous_ofReal.comp S.lam.continuous⟩

theorem scalar_bound : ‖S.scalar‖ ≤ S.maxScale := by
  refine (ContinuousMap.norm_le _ S.nonneg).mpr fun t => ?_
  change ‖(S.lam t:ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (S.pos _).le]
  exact S.upper t

def velocity (A : Diagonal P E m) (N X : P.Paths G K E m) :=
  (clock G (ENNReal.ofReal K) P.W E m S.scalar).map
    (A.act G K X + (project G (ENNReal.ofReal K) P.W (band G K)).map E m N)

theorem velocity_coeff (A : Diagonal P E m) (N X : P.Paths G K E m) (j : ℤ) (t : P.Time) :
    coeff (S.velocity A N X) j t =
      (S.lam t:ℂ) • (A.atMode (G.freq j) (coeff X j) t + (band G K).indicator (coeff N) j t) := by
  rw [velocity,clock_coeff,coeff_add,add_apply,project_coeff,A.coefficient]
  rfl

theorem velocity_off (A : Diagonal P E m) (N X : P.Paths G K E m)
    (hx : ∀ j ∉ active G K, coeff X j = 0) {j : ℤ} (hj : j ∉ band G K) :
    coeff (S.velocity A N X) j = 0 := by
  refine ContinuousMap.ext fun t => ?_
  rw [S.velocity_coeff,hx j (fun h => hj h.2),map_zero,indicator_of_notMem hj]
  change (S.lam t:ℂ) • ((0:Jet E m) + 0) = 0
  rw [add_zero,smul_zero]

theorem velocity_zero (A : Diagonal P E m) (N X : P.Paths G K E m)
    (hx : ∀ j ∉ active G K, coeff X j = 0) (hK : 0 ≤ K) (t : P.Time) :
    coeff (S.velocity A N X) 0 t = (S.lam t:ℂ) • coeff N 0 t := by
  have hz : (0:ℤ) ∈ band G K := by
    simpa only [band,mem_ofPred_eq,G.freq_zero,abs_zero] using hK
  rw [S.velocity_coeff,hx 0 (fun h => h.1 rfl),map_zero,indicator_of_mem hz]
  change (S.lam t:ℂ) • ((0:Jet E m) + coeff N 0 t) = _
  rw [zero_add]

def velocityCost (A : Diagonal P E m) (C : ℝ) :=
  S.maxScale * (A.cost * (P.jetCost m * C) + P.workCost m)

theorem velocity_bound (A : Diagonal P E m) (O : Observation E m H) (N X : P.Paths G K E m)
    (h : (P.Z O).mass X ≤ C * P.Y O N) :
    ‖S.velocity A N X‖ ≤ S.velocityCost A C * P.Y O N := by
  have hX := (P.Z_compare O X).2.trans (mul_le_mul_of_nonneg_left h (P.jetCost_pos m).le)
  have hN := (project_contract (band G K) N).trans ((P.workMass_compare N).1.trans (P.work_le_Y O N))
  have he := (A.norm_apply X).trans (mul_le_mul_of_nonneg_left hX A.nonneg)
  have hr := (norm_add_le _ _).trans (add_le_add he hN)
  have hc := (clock G (ENNReal.ofReal K) P.W E m S.scalar).norm_map
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul (hc.trans S.scalar_bound) hr (norm_nonneg _) S.nonneg).trans_eq
      (by unfold velocityCost; ring))

variable (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (B : C(P.Time,ℝ))

theorem velocity_dx (N X : P.Paths G K (domain ε) m) (j : ℤ) (hj : j ∈ band G K)
    (t : P.Time) :
    symbol (G.freq j) • coeff (S.velocity (S.full w hm hp B) N X) j t =
      w.generatorCLM m (S.lam t * G.freq j) (B t) (coeff X j t) +
        symbol (S.lam t * G.freq j) • coeff N j t := by
  have he : symbol (G.freq j) * S.lam t = symbol (S.lam t * G.freq j) := by
    simp only [symbol,Complex.ofReal_mul]
    ring
  rw [S.velocity_coeff,indicator_of_mem hj,smul_smul,he,smul_add,S.generator]

def Responds (k : ℝ) (N X : Path P ε m) :=
  ∀ t : P.Time, HasDerivWithinAt (extend X)
    (w.generatorCLM m (S.lam t * k) (B t) (X t) +
      symbol (S.lam t * k) • N t) (Icc P.a 0) t.val

theorem velocity_deriv (N X : P.Paths G K (domain ε) m)
    (hx : ∀ j ∉ active G K, coeff X j = 0)
    (he : ∀ j ∈ active G K, S.Responds w B (G.freq j) (coeff N j) (coeff X j))
    (j : ℤ) (hj : G.freq j ≠ 0) :
    P.TimeDeriv (coeff X j)
      (symbol (G.freq j) • coeff (S.velocity (S.full w hm hp B) N X) j) := by
  intro t ht
  rw [P.extend_smul _ _ ht,extend_on _ ht]
  by_cases hi : j ∈ band G K
  · rw [S.velocity_dx w hm hp B N X j hi ⟨t,ht⟩]
    have hj' : j ≠ 0 := fun h => hj (by rw [h,G.freq_zero])
    exact he j ⟨hj',hi⟩ ⟨t,ht⟩
  rw [S.velocity_off _ _ _ hx hi,hx j (fun h => hi h.2)]
  change HasDerivWithinAt (extend (0 : Path P ε m)) (symbol (G.freq j) • (0:Jet (domain ε) m))
    (Icc P.a 0) t
  rw [smul_zero]
  exact (hasDerivWithinAt_const t (Icc P.a 0) (0:Jet (domain ε) m)).congr_of_mem
    (fun r hr => extend_on _ hr) ht

theorem primitive {R T : ℝ} (O : Observation (domain ε) m H) (hK : 0 ≤ K)
    (N X : P.Paths G K (domain ε) m)
    (hi : P.Initial O N X R T) (hx : ∀ j ∉ active G K, coeff X j = 0)
    (he : ∀ j ∈ active G K, S.Responds w B (G.freq j) (coeff N j) (coeff X j))
    (hb : (P.Z O).mass X ≤ C * P.Y O N) :
    ∃ U : P.Paths G K (domain ε) m, P.Inverse O N U X
      (S.velocity (S.full w hm hp B) N X) C R T (S.velocityCost (S.full w hm hp B) C) :=
  P.inverse O hK N X _ hi hx (S.velocity_deriv w hm hp B N X hx he)
    hb (S.velocity_bound _ O N X hb)

end GsqgSingular.LateGraph.Moving.Stretch
