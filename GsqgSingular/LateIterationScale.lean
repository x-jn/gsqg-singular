/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationBall
public import GsqgSingular.LateIterationPacket
public import GsqgSingular.LateGraphBounds
public import GsqgSingular.PacketBudgetScale

@[expose] public section

/-!
# Actual clocks, bands and inverse estimates in the packet iteration

The parent threshold depends on fixed exponents and constants and
precedes every choice of path, frequency, parameter or iteration.
We allow an arbitrary fixed Lipschitz constant divided by L.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open StripTimes Propagator PacketBudget Real

variable {α ε Q C E l F β t : ℝ} {φ χ : ℝ → ℝ} {m n : ℕ} {B : ℕ → ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem small_cost {M : ℝ} (ha : 1 < α) (hu : α < 2) (hβ : 1000 ≤ β)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hF : 0 ≤ F) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, 1 ≤ nextScale l ∧
      2 * updateCost M C l * (nextScale l)^(-2*β) ≤ (nextScale l)^(-β) ∧
      q l ^ n * remote α l + (F / nextScale l) * updateCost M C l ≤ 1/2 := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)
  have hp : 0 < F+1 := by positivity
  have hη := div_pos (by norm_num : (0:ℝ)<1/4) hp
  filter_upwards [hL.eventually_ge_atTop 1, updateCost_small hM hC hη,
    commutator_cost ha hu (by norm_num : (0:ℝ)<1/4) n] with l hl hc hm
  rw [rpow_natCast] at hm
  have hℓ := zero_lt_one.trans_le hl
  have hh := (div_le_iff₀ hℓ).mpr hc
  have he := (le_div_iff₀' hp).mp hh
  have hk : 0 ≤ updateCost M C l / nextScale l :=
    div_nonneg (updateCost_nonneg hC _ _) hℓ.le
  have hprice : updateCost M C l / nextScale l ≤ 1 / 4 := by
    linarith only [he,hk,mul_nonneg hF hk]
  refine ⟨hl,ball_room hl hβ ((div_le_iff₀ hℓ).mp hprice),?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  unfold remote
  linarith only [hm,he,hk]

variable (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)
  (hχ : GraphKernel.Window χ)
  (D : Motion (nextScale l) E) (H M : ℝ)
  (O : Observation (domain ε) m V)

def physical (N U X : Packet α ε m b c D H M →
    Packet α ε m b c D H M) :
    Scheme (D.clock α b c) (grid H l) (domain ε) m (cap_nonneg M l) (radius α 30 l) where
  scale := D.stretch α b c
  cut := D.cut w hm hp b c hχ (radius α 20 l)
  full := D.full w hm hp b c
  N := N
  V := U
  X := X

variable {w hm hp b c D H M O} {N U X : Packet α ε m b c D H M → Packet α ε m b c D H M}

theorem linear_step (s : D.Standard w hm hp b c H M C B t n)
    (h : ∀ f, D.Solution w hm hp b c O f (U f) (X f) C)
    (i : ℕ) (hi : i < rounds (mass M l)) (f : Packet α ε m b c D H M) :
    let S := physical w hm hp b c hχ D H M N U X
    ((D.clock α b c).Z O).mass (S.correction i f) ≤ updateCost M (Motion.factor (B m) C) l *
      (D.clock α b c).Y O f ∧
    (D.clock α b c).Y O (S.commutator i f) ≤
      q l ^ n * remote α l * (D.clock α b c).Y O f :=
  ⟨(s.localized (h f) hi).2,s.comm (h f) hi hχ⟩

abbrev InitialRow (α ε : ℝ) (m b c : ℕ) (D : Motion (nextScale l) E) (H M : ℝ) :=
  Row (D.clock α b c) (grid H l) (cap M l) (domain ε) m

def Controlled (S : Scheme (D.clock α b c) (grid H l) (domain ε) m
    (cap_nonneg M l) (radius α 30 l)) (O : Observation (domain ε) m V)
    (r : InitialRow α ε m b c D H M) (β p : ℝ) : Prop :=
  ∀ i ≤ rounds (mass M l), S.offset O r i ≤ (nextScale l)^(-β) ∧
    S.charge O r i ≤ (1/2:ℝ)^i * (nextScale l)^(-2*β) ∧
    (∑ k ∈ Finset.range i, S.charge O r k) + 2 * S.charge O r i ≤ 2 * (nextScale l)^(-2*β) ∧
    S.offset O r i ≤ p * ∑ k ∈ Finset.range i, S.charge O r k

theorem physical_bound (s : D.Standard w hm hp b c H M C B t n)
    (h : ∀ f, D.Solution w hm hp b c O f (U f) (X f) C)
    (hF : 0 ≤ F) (hL : 1 ≤ nextScale l)
    (hroom : 2 * updateCost M (Motion.factor (B m) C) l * (nextScale l)^(-2*β) ≤
      (nextScale l)^(-β))
    (hsmall : q l ^ n * remote α l +
      (F / nextScale l) * updateCost M (Motion.factor (B m) C) l ≤ 1/2)
    (r : InitialRow α ε m b c D H M)
    (hinit : (D.clock α b c).Y O r.f ≤ (nextScale l)^(-2*β))
    (hNL : (physical w hm hp b c hχ D H M N U X).LipschitzOnBall O r
      (F / nextScale l) ((nextScale l)^(-β))) :
    Controlled (physical w hm hp b c hχ D H M N U X) O r β
      (updateCost M (Motion.factor (B m) C) l) :=
  Scheme.bound _ _ _ (updateCost_nonneg (Motion.factor_nonneg (s.pos m).le s.nonneg) _ _)
    (div_nonneg hF (zero_le_one.trans hL)) hroom hsmall hinit
    (linear_step (N := N) hχ s h) hNL

/-- One threshold works simultaneously for all possible selected
responses, initial rows and nonlinearities obeying the stated bounds. -/
theorem scale (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)
    (I : LateGraph.Range) (hβ : 1000 ≤ β) (hH : 0 ≤ H) (hM : 0 < M) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (O : Observation (domain ε) m V) (E : ℝ) :
    ∃ B : ℕ → ℝ, ∃ t : ℝ, ∃ n : ℕ, (∀ a, 0 < B a) ∧ 0 < t ∧
      ∀ᶠ l : ℝ in atTop, ∀ D : Motion (nextScale l) E, D.f ∈ Icc I.lo I.hi →
        D.Standard w hm hp b c H M C B t n ∧
        ∀ (N U X : Packet α ε m b c D H M → Packet α ε m b c D H M),
        (∀ f, D.Solution w hm hp b c O f (U f) (X f) C) →
        ∀ r : InitialRow α ε m b c D H M,
        (D.clock α b c).Y O r.f ≤ (nextScale l)^(-2*β) →
        (physical w hm hp b c hχ D H M N U X).LipschitzOnBall O r
          (F / nextScale l) ((nextScale l)^(-β)) →
        Controlled (physical w hm hp b c hχ D H M N U X) O r β
          (updateCost M (Motion.factor (B m) C) l) := by
  obtain ⟨B,t,n,hB,ht,h⟩ := I.standard (E := E) w hm hp b c hH hM hC
  refine ⟨B,t,n,hB,ht,?_⟩
  filter_upwards [h,small_cost w.lower w.upper hβ hM.le
    (Motion.factor_nonneg (hB m).le hC) hF n] with l h hs
  intro D hD
  have s := h D hD
  refine ⟨s,?_⟩
  intro N U X h
  exact physical_bound (N := N) hχ s h hF hs.1 hs.2.1 hs.2.2

end GsqgSingular.LateIteration
