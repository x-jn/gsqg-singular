/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariation

@[expose] public section

/-!
# Parameter dependence through the full series of graph operators

The majorant for the sum over degrees uses the small ball of each
individual parameter. No common norm on all parameters is assumed.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z : Type*} [TopologicalSpace Z] {T ε r b a : ℝ} {G : Grid} {m : ℕ}
    {E : Set ℝ} [CompactSpace E] {W : Z → Weights (Time T)}

theorem continuous_expansion (F : ∀ z, Expansion G (W z) E m b a)
    (u : ∀ z, Space G ∞ (W z) E m) (hw : ∀ z t, (W z).w t = 1)
    (hf : ∀ n j, Continuous fun z =>
      coeff (((F z).family n).operator ∞ (fun _ => u z)) j)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : a*r < 1)
    (hu : ∀ z, ‖u z‖ ≤ r) (j : ℤ) :
    Continuous fun z => coeff (((F z).series ∞).sum (u z)) j := by
  let g := fun n z => coeff ((F z).series ∞ n (fun _ => u z)) j
  have hc (n : ℕ) : Continuous (g n) := by
    cases n with
    | zero =>
      simp only [g,Expansion.series,zero_apply,coeff,map_zero]
      exact continuous_const
    | succ n => exact hf n j
  have hd (n : ℕ) (z : Z) : ‖g n z‖ ≤ b * (n + 1 : ℝ)^m * (a*r)^n := by
    have hp := ((F z).bounds ∞).coeff n
    refine (single_norm (hw z) _ j).trans ((((F z).series ∞ n).le_opNorm
      (fun _ => u z)).trans ?_)
    rw [Fin.prod_const,mul_pow,← mul_assoc]
    exact mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) (hu z) n)
      (by positivity) ((norm_nonneg _).trans hp)
  have hsum := Series.summable_majorant m b hb (mul_nonneg ha hr) hs
  refine (continuous_tsum hc hsum hd).congr fun z => ?_
  have hsmall := (mul_le_mul_of_nonneg_left (hu z) ha).trans_lt hs
  have hh := ((F z).series ∞).hasSum (x := u z)
    (by simpa using ((F z).bounds ∞).in_radius hsmall)
  exact ((atIndex G ∞ (W z) E m j).hasSum hh).tsum_eq

variable [FirstCountableTopology Z] {C : Z → Clock T}
    {u : ∀ z, (C z).Paths G (domain ε) m}

def Varies (u : ∀ z, (C z).Paths G (domain ε) m) :=
  ∀ j, Continuous fun z => coeff (u z) j

theorem continuous_graph (D : KernelData ε m)
    (hc : Continuous fun z => (C z).scale)
    (h : ∀ z, (C z).Reserve 1 m) (hr : 0 ≤ r)
    (hs : ∀ z, (C z).distortion^m*r ≤ 1/32)
    (hu : ∀ z, ‖u z‖ ≤ r) (hd : Varies u) (j : ℤ) :
    Continuous fun z => coeff
      (((graph G (C z).physical D (fun _ => le_rfl)).series ∞).sum (Clock.up (u z))) j := by
  let F := fun z => graph G (C z).physical D (fun _ => le_rfl)
  refine continuous_expansion F (fun z => Clock.up (u z)) (fun _ _ => rfl)
    ?_ D.cost_nonneg (by norm_num) (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
    (fun z => Clock.promote_ball (hs z) (hu z)) j
  intro n i
  have hb : 0 ≤ D.cost * (↑(n+1)+1:ℝ)^m * 8^(n+1) := by
    have := D.cost_nonneg
    positivity
  refine continuous_operator (U := fun z _ => (C z).physical) (W := fun z => (C z).physical)
    (fun z => (F z).family n) (fun z _ => Clock.up (u z)) ?_
    (fun z => (F z).bound n) hb hr ?_ i
  · intro k
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hω : Continuous (fun p : Z × Time T => (C p.1).scale p.2) :=
      (hc.comp continuous_fst).eval continuous_snd
    refine D.output_continuous (u := fun p : Z × Time T =>
      fun i => coeff (Clock.up (u p.1)) (k i) p.2) hω (fun p => ((C p.1).pos p.2).le)
      (continuous_const (y := fun i => G.freq (k i))) (continuous_pi fun i => ?_)
    change Continuous (fun p : Z × Time T => coeff (Clock.up (u p.1)) (k i) p.2)
    simp only [Clock.coeff_up]
    exact ((hd _).comp continuous_fst).eval continuous_snd
  · intro z _ n t
    rw [Clock.coeff_up]
    exact moving_tail (h z) (hu z) n t

theorem varies_self (D : KernelData ε m) {ν : Z → C(Time T, ℂ)}
    (hc : Continuous fun z => (C z).scale) (hv : Continuous ν)
    (h : ∀ z, (C z).Reserve 1 m) (hr : 0 ≤ r)
    (hs : ∀ z, (C z).distortion^m*r ≤ 1/32)
    (hu : ∀ z, ‖u z‖ ≤ r) (hd : Varies u) :
    Varies (fun z => Clock.selfPart D (ν z) (u z)) := by
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hg := continuous_graph D hc h hr hs hu hd j
  have hs₁ := (hv.comp (continuous_fst : Continuous (@Prod.fst Z (Time T)))).eval continuous_snd
  have hs₂ := (hg.comp (continuous_fst : Continuous (@Prod.fst Z (Time T)))).eval continuous_snd
  refine (hs₁.smul hs₂).congr fun z => ?_
  simp only [Function.comp_apply,Function.uncurry,Clock.selfPart,Clock.coeff_down,clock_coeff]
  rfl

end GsqgSingular.SlowGraph.Parameter
