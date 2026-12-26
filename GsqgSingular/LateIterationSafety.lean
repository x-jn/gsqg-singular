/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationSeed
public import GsqgSingular.LateGraphMotion

@[expose] public section

/-!
# Uniform domains for the nonlinear solve on physical clocks

The threshold is uniform over all prescribed motions with the given
lower growth coefficient and upper terminal frequency. It does not
depend on the carrier or on the number of solves.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator PacketBudget StripTimes
open scoped LateGraph.Moving

variable {E R d C L α : ℝ} {m b c : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {G : Grid} {K : ℝ}
    {F : Set ℝ} [CompactSpace F]

theorem stretch_limits (D : Motion L E) (hf : D.f ≤ R) (α : ℝ) (b c : ℕ) :
    (∀ t, (D.stretch α b c).lam t ≤ Hyperplane.scaleQ L ^ ⌈E⌉₊) ∧
    ∀ t : (D.clock α b c).Time, t.val ∈ (D.clock α b c).J →
      (D.stretch α b c).lam t ≤ R + 1 := by
  constructor
  · exact fun t => (le_add_of_nonneg_right (D.law.pos t t.property).2.le).trans (D.upper t)
  intro t ht
  change D.lam t ≤ R + 1
  have hs : -FirstScale.duration D.c₀ D.f L ≤ t.val := ht.1
  have h := D.law.terminal t ⟨by linarith only [hs,D.time_pos],ht.2⟩
  have hq : Hyperplane.scaleQ L ^ (-(1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Hyperplane.scaleQ_ge_one L) (by norm_num)
  linarith only [h,hq,hf,(D.law.pos t t.property).2,le_abs_self (D.lam t-D.f)]

theorem safety (hd : 0 < d) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (α E : ℝ) (b c p m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ D : Motion (nextScale l) E, d ≤ D.c₀ → D.f ≤ R →
      let P := D.clock α b c
      let S := D.stretch α b c
      JetBudget S m (P.L^ballPower α m / 128) ∧
      ∀ {G : Grid} {K : ℝ} {F : Set ℝ} [CompactSpace F], ∀ u : P.Paths G K F m,
        P.sliceMass P.I u ≤ q l ^ p → P.sliceMass P.J u ≤ C → PlainSmall S u (1/128) := by
  have hr : 1 ≤ R + 1 := le_add_of_nonneg_left hR
  filter_upwards [jet_room hd hr α ⌈E⌉₊ c m, seed_room hd hr hC ⌈E⌉₊ p m] with l hj hs
  intro D hd' hf
  let P := D.clock α b c
  let S := D.stretch α b c
  have hh : d * nextScale l ≤ P.h * P.S :=
    (mul_le_mul_of_nonneg_right hd' D.positive.le).trans_eq (D.growth_duration α b c).symm
  obtain ⟨he,hl⟩ := stretch_limits D hf α b c
  have hp : P.r₀ ≤ 1 := (div_le_one (pow_pos D.positive 78)).mpr (one_le_pow₀ D.large)
  refine ⟨?_,hs P rfl rfl hh S he hl⟩
  intro t
  exact hj P rfl rfl rfl hp hh t (max 1 (S.lam t))
    (zero_le_one.trans (le_max_left _ _))
    (max_le (one_le_pow₀ (q_ge_one l)) (he t))
    (fun ht => max_le hr (hl t ⟨ht,t.property.2⟩))

theorem background_safety {P : Moving} {S : Moving.Stretch P} {O : Observation F m V}
    (h : JetBudget S m (P.L^ballPower α m / 128))
    {f v z : P.Paths G K F m}
    (hf : PlainSmall S f (1/128)) (hv : PlainSmall S v (1/128))
    (hz : (P.Z O).mass z ≤ P.L^(-ballPower α m)) :
    PlainSmall S (f+v) (1/64) ∧ PlainSmall S z (1/64) ∧
      PlainSmall S (v+z) (1/64) ∧ PlainSmall S (f+(v+z)) (1/32) := by
  have hh := h.ball hz
  have ht : PlainSmall S (v+z) (1/64) := (hv.add hh).mono (by norm_num)
  exact ⟨(hf.add hv).mono (by norm_num),hh.mono (by norm_num),ht,
    (hf.add ht).mono (by norm_num)⟩

end GsqgSingular.LateIteration
