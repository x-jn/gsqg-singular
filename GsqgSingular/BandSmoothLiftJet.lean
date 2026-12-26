/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothUniformJet
public import GsqgSingular.BandSmoothFold

@[expose] public section

/-!
# Lifting jets from the upper interval to the two-strip domain

The derivative coordinates have alternating parity after reflection.
The construction works directly with the closed intervals, including
the four one-sided endpoint derivatives.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet Horizontal.Compactness

variable {ε q R d : ℝ} {m : ℕ}

instance compactUpper (ε : ℝ) : CompactSpace (I ε) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

namespace Smooth

def lower (ε : ℝ) := Icc (-1-ε) (-1+ε)

theorem lower_neg : MapsTo (fun z => -z) (lower ε) (I ε) := by
  intro z hz
  exact ⟨by dsimp; linarith [hz.2],by dsimp; linarith [hz.1]⟩

theorem upper_local (s : Scales q R ε) {z : ℝ} (hz : z ∈ I ε) :
    I ε ∈ 𝓝[domain ε] z := by
  have hp : 0 < z := by linarith [(s.point hz).1]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with y hy hp'
  exact hy.resolve_left fun hn => by linarith [hn.2,s.thin,mem_Ioi.mp hp']

theorem lower_local (s : Scales q R ε) {z : ℝ} (hz : z ∈ lower ε) :
    lower ε ∈ 𝓝[domain ε] z := by
  have hp : z < 0 := by linarith [hz.2,s.thin]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with y hy hp'
  exact hy.resolve_right fun hn => by linarith [hn.1,s.thin,mem_Iio.mp hp']

def liftValue (d : ℝ) (j : ℕ) (g : ℝ → ℂ) (y : ℝ) :=
  if 0 < y then g y else -(d:ℂ)*(-1)^j * g (-y)

variable {j : ℕ} {g : ℝ → ℂ} {y : ℝ}

theorem lift_upper (s : Scales q R ε) (hy : y ∈ I ε) :
    liftValue d j g y = g y :=
  ite_eq_left (by linarith [(s.point hy).1])

theorem lift_lower (s : Scales q R ε) (hy : y ∈ lower ε) :
    liftValue d j g y = -(d:ℂ)*(-1)^j * g (-y) :=
  ite_eq_right (by linarith [hy.2,s.thin])

theorem lift_continuousOn (s : Scales q R ε) (hg : ContinuousOn g (I ε)) :
    ContinuousOn (liftValue d j g) (domain ε) := by
  have h₁ : ContinuousOn (liftValue d j g) (lower ε) :=
    (continuousOn_const.mul (hg.comp continuous_neg.continuousOn lower_neg)).congr
      (fun _ hz => lift_lower s hz)
  have h₂ : ContinuousOn (liftValue d j g) (I ε) :=
    hg.congr (fun _ hz => lift_upper s hz)
  exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc

theorem lift_derivative (s : Scales q R ε) {g' : ℝ → ℂ}
    (hg : ∀ z ∈ I ε, HasDerivWithinAt g (g' z) (I ε) z) (hy : y ∈ domain ε) :
    HasDerivWithinAt (liftValue d j g) (liftValue d (j+1) g' y) (domain ε) y := by
  rcases hy with hy|hy
  · have hm : HasDerivWithinAt (fun z : ℝ => -z) (-1) (lower ε) y :=
      (hasDerivAt_id' y).neg.hasDerivWithinAt
    have h₁ := (hg (-y) (lower_neg hy)).scomp y hm lower_neg
    have h₂ := h₁.const_mul (-(d:ℂ)*(-1)^j)
    rw [lift_lower s hy]
    have h₃ : HasDerivWithinAt (liftValue d j g)
        (-(d:ℂ)*(-1)^j * ((-1:ℝ) • g' (-y))) (lower ε) y :=
      h₂.congr_of_mem (fun _ hz => lift_lower s hz) hy
    simpa only [Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one,pow_succ,mul_assoc]
      using h₃.mono_of_mem_nhdsWithin (lower_local s hy)
  rw [lift_upper s hy]
  exact ((hg y hy).congr_of_mem (fun _ hz => lift_upper s hz) hy).mono_of_mem_nhdsWithin
    (upper_local s hy)

def extendComponent (s : Scales q R ε) (d : ℝ) (j : ℕ) (v : C(I ε,ℂ)) :
    C(domain ε,ℂ) :=
  ⟨(domain ε).domRestrict (liftValue d j (rep v)),
    continuousOn_iff_continuous_domRestrict.mp (lift_continuousOn s (continuousOn_rep _ _))⟩

theorem extendComponent_value (s : Scales q R ε) (d : ℝ) (j : ℕ) (v : C(I ε,ℂ))
    (hy : y ∈ domain ε) :
    rep (extendComponent s d j v) y = liftValue d j (rep v) y :=
  rep_of_mem _ hy

theorem extendComponent_norm (s : Scales q R ε) (hd : |d| = 1)
    (j : ℕ) (v : C(I ε,ℂ)) : ‖extendComponent s d j v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro y
  change ‖liftValue d j (rep v) y‖ ≤ _
  rcases y.property with hy|hy
  · rw [lift_lower s hy,norm_mul,norm_mul,norm_pow,norm_neg,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,hd,norm_one,one_pow,one_mul,one_mul,
      rep_of_mem _ (lower_neg hy)]
    exact v.norm_coe_le_norm _
  rw [lift_upper s hy,rep_of_mem v (show (y : ℝ) ∈ I ε from hy)]
  exact v.norm_coe_le_norm _

def extendJet (s : Scales q R ε) (d : ℝ) (u : Jet (I ε) m) : Jet (domain ε) m := by
  refine VerticalJet.mk _ _ (fun i => extendComponent s d i.val (coord (I ε) m i u)) ?_
  intro i y hy
  rw [extendComponent_value _ _ _ _ hy]
  have h₁ := deriv_piece (I ε) m u i (I ε) (Subset.rfl)
    isCompact_Icc (convex_Icc _ _)
  exact (lift_derivative (d := d) (j := i.val) s h₁ hy).congr_of_mem
    (fun _ hz => extendComponent_value _ _ _ _ hz) hy

theorem extendJet_norm (s : Scales q R ε) (hd : |d| = 1) (u : Jet (I ε) m) :
    ‖extendJet s d u‖ ≤ ‖u‖ := by
  rw [norm_eq_sum,norm_eq_sum]
  exact Finset.sum_le_sum fun i _ => extendComponent_norm s hd _ _

theorem extendJet_zero (s : Scales q R ε) (d : ℝ) (u : Jet (I ε) m) (hy : y ∈ domain ε) :
    value 0 (extendJet s d u) y = liftValue d 0 (value 0 u) y := by
  rw [value,value,component_eq _ _ (Nat.zero_le _),component_eq _ _ (Nat.zero_le _)]
  exact extendComponent_value s d _ _ hy

end Smooth

abbrev UpperJet (ε : ℝ) (m : ℕ) := Jet (I ε) m

namespace Smooth

variable {y : ℝ}

def restrictComponent (v : C(domain ε,ℂ)) : C(I ε,ℂ) :=
  v.comp ⟨Set.inclusion (show I ε ⊆ domain ε from fun _ hz => Or.inr hz),
    continuous_inclusion _⟩

theorem restrictComponent_value (v : C(domain ε,ℂ)) (hy : y ∈ I ε) :
    rep (restrictComponent v) y = rep v y := by
  rw [rep_of_mem _ hy,rep_of_mem _ (show y ∈ domain ε from Or.inr hy)]
  rfl

def restrictJet (u : Jet (domain ε) m) : UpperJet ε m := by
  refine VerticalJet.mk _ _ (fun i => restrictComponent (coord (domain ε) m i u)) ?_
  intro i y hy
  rw [restrictComponent_value _ hy]
  have h₁ := deriv_piece (domain ε) m u i (I ε) (fun _ hz => Or.inr hz)
    isCompact_Icc (convex_Icc _ _) y hy
  exact h₁.congr_of_mem (fun _ hz => restrictComponent_value _ hz) hy

theorem restrictJet_norm (u : Jet (domain ε) m) : ‖restrictJet u‖ ≤ ‖u‖ := by
  rw [norm_eq_sum,norm_eq_sum]
  refine Finset.sum_le_sum fun i _ => (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  intro z
  exact (coord _ _ i u).norm_coe_le_norm ⟨z,Or.inr z.property⟩

theorem restrictJet_zero (u : Jet (domain ε) m) (hy : y ∈ I ε) :
    value 0 (restrictJet u) y = value 0 u y := by
  rw [value,value,component_eq _ _ (Nat.zero_le _),component_eq _ _ (Nat.zero_le _)]
  exact restrictComponent_value _ hy

end Smooth
open Smooth

theorem T_jet_uniform (s : Scales q R ε) {φ : ℝ → ℝ} (h : Bump ε φ) (m : ℕ) :
    ∃ D > 0, ∀ (k d : ℝ), |d| = 1 → ∀ u : UpperJet ε m,
      (∀ z ∈ I ε, Integrable (signedRow q k d (value 0 u) z) (density φ)) ∧
      ∃ v : UpperJet ε m, ‖v‖ ≤ D*‖u‖ ∧ EqOn (value 0 v)
        (fun z => ∫ w, signedRow q k d (value 0 u) z w ∂density φ) (I ε) := by
  obtain ⟨D,hD,hd⟩ := graph_jet_uniform s h m
  refine ⟨D,hD,?_⟩
  intro k d hd' u
  let U := extendJet s d u
  have he : Paired (density φ) d (value 0 U) (value 0 u) := by
    filter_upwards [h.profile.strip] with z hz
    have hz' : -z ∈ lower ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    rw [show U = extendJet s d u from rfl,extendJet_zero s _ _ (Or.inr hz),
      extendJet_zero s _ _ (Or.inl hz'),lift_upper s hz,lift_lower s hz',
      pow_zero,mul_one,neg_neg]
    exact ⟨rfl,rfl⟩
  obtain ⟨hi,_,V,hV,hv⟩ := hd k (value 0 U) ‖u‖ ⟨U,extendJet_norm s hd' u,fun _ _ => rfl⟩
  refine ⟨fun z hz => (he.integral s h.profile hz (hi z)).1,
    restrictJet V,(restrictJet_norm _).trans hV,fun z hz => ?_⟩
  rw [restrictJet_zero _ hz,hv (Or.inr hz)]
  exact (he.integral s h.profile hz (hi z)).2

end GsqgSingular.Band
