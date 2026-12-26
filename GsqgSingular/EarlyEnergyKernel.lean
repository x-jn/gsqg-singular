/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPlane

@[expose] public section

/-!
# The weighted top-order commutator in the early packet

Work one component at a time. Compact support of the continuous
regularization justifies ordinary Fubini. The estimates depend only on
the envelope mass of the singular kernel, uniformly in the inner radius.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
attribute [local instance] planeHaar
open PV (radius radius_nonneg norm_le_radius)
open PV.Convolution (Bound modulus envelope envelope_nonneg)

variable {k f g a Ω : Field} {R d B C H : ℝ}

/-- Exact skew symmetry on the plane, before inserting either weight. -/
theorem act_skew (hk : Test k) (ho : ∀ z, k (-z) = -k z)
    (hf : Test f) (hg : Test g) :
    pair f (act k g) = -pair g (act k f) := by
  rw [action_pair_swap hk hf hg.cont, action_pair_swap hk hg hf.cont,
    ← integral_neg_eq_self (fun z => k z * ∫ x, f x * g (x-z)) volume, ← integral_neg]
  congr 1
  funext z
  rw [ho, neg_mul]
  congr 2
  rw [← integral_sub_right_eq_self (fun x => f x * g (x - -z)) z]
  simp only [sub_neg_eq_add, sub_add_cancel, mul_comm]

def comm (k a f : Field) : Field := a * act k f - act k (a * f)

theorem Test.comm (hk : Test k) (ha : Continuous a) (hf : Test f) : Test (comm k a f) :=
  ((hk.act hf).left ha).sub (hk.act (hf.left ha))

/-- A relative finite difference on the support of k suffices. The test g
may be a weighted version of f and a may be unbounded. -/
theorem comm_norm (hk : Test k) (hR : 0 < R) (hK : Bound k R C)
    (ha : Continuous a) (hf : Test f) (hg : Test g) (hB : 0 ≤ B)
    (h : ∀ x z, k z ≠ 0 → |(a x - a (x-z)) * f (x-z)| ≤
      B * modulus R z * |g (x-z)|) :
    norm₂ (comm k a f) ≤ C * B * norm₂ g := by
  have hC := hK.nonneg hR
  refine norm₂_of_dual (hk.comm ha hf)
    (mul_nonneg (mul_nonneg hC hB) (norm₂_nonneg _)) ?_
  intro v hv
  have hv' := hv.mul ha
  have hf' := hf.left ha
  rw [comm, pair_sub hv (ha.mul (hk.act hf).cont) (hk.act hf').cont,
    show pair v (a * act k f) = pair (v*a) (act k f) by
      simp only [pair, Pi.mul_apply, mul_assoc],
    action_pair_swap hk hv' hf.cont, action_pair_swap hk hv hf'.cont,
    ← integral_sub (action_pair_integrable hk hv' hf)
      (action_pair_integrable hk hv hf')]
  have h₀ := norm₂_nonneg v
  have h₁ := norm₂_nonneg g
  let A := B * (norm₂ v * norm₂ g)
  have hA : 0 ≤ A := mul_nonneg hB (mul_nonneg h₀ h₁)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.mul_const A)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : k z = 0
    · simp [hz, envelope]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, envelope, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hshift : Continuous (fun x : Point => x-z) := continuous_id.sub continuous_const
    have hmo : 0 ≤ modulus R z :=
      le_min (div_nonneg (radius_nonneg z) hR.le) zero_le_one
    have hI : Integrable (fun x => (v*a) x * f (x-z)) := hv'.int_mul (hf.cont.comp hshift)
    have hJ : Integrable (fun x => v x * (a*f) (x-z)) := hv.int_mul (hf'.cont.comp hshift)
    rw [← integral_sub hI hJ]
    refine (translated_test hv hg z (mul_nonneg hB hmo) ?_).trans_eq ?_
    · intro x
      simp only [Pi.mul_apply]
      rw [show v x * a x * f (x-z) - v x * (a (x-z) * f (x-z)) =
        v x * ((a x - a (x-z)) * f (x-z)) by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left (h x z hz) (abs_nonneg _)).trans_eq (by ring)
    unfold A
    ring
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hK.mass hA).trans_eq (by unfold A; ring)

/-- A uniform C¹ estimate for the multiplier is used at the top order. -/
structure Coefficient (a : Field) (B : ℝ) : Prop where
  cont : Continuous a
  nonneg : 0 ≤ B
  bound : ∀ x, |a x| ≤ B
  difference : ∀ x z, |a x - a (x-z)| ≤ 2 * B * modulus 1 z

theorem act_diagonal (hk : Test k) (hK : Bound k 1 C) (hf : Test f)
    (ha : Coefficient a B) :
    |pair (f * a) (act k f)| ≤ C * B * area f := by
  have hq : pair f (comm k a f) = 2 * pair (f * a) (act k f) := by
    rw [comm, pair_sub hf (ha.cont.mul (hk.act hf).cont) (hk.act (hf.left ha.cont)).cont,
      act_skew hk hK.odd hf (hf.left ha.cont), mul_comm a f, sub_neg_eq_add, two_mul]
    simp only [pair, Pi.mul_apply, mul_assoc]
  have hh := comm_norm hk zero_lt_one hK ha.cont hf hf (mul_nonneg zero_le_two ha.nonneg)
    (fun x z _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha.difference x z) (abs_nonneg _))
  have ht := (pair_abs_le hf (hk.comm ha.cont hf)).trans
    (mul_le_mul_of_nonneg_left hh (norm₂_nonneg _))
  rw [hq, abs_mul, abs_of_pos zero_lt_two] at ht
  apply le_of_mul_le_mul_left _ zero_lt_two
  refine ht.trans_eq ?_
  rw [← norm₂_self]
  ring

/-- A positive weight need only have a relative modulus on kernel shifts. -/
structure Weight (Ω : Field) (d H : ℝ) : Prop where
  cont : Continuous Ω
  one : ∀ x, 1 ≤ Ω x
  scale : 1 ≤ d
  nonneg : 0 ≤ H
  variation : ∀ x z, ‖z‖ ≤ d → |Ω x - Ω (x-z)| ≤ H * modulus d z * Ω (x-z)

theorem Weight.pos (hw : Weight Ω d H) (x : Point) : 0 < Ω x := zero_lt_one.trans_le (hw.one x)

theorem weighted_comm (hk : Test k) (hK : Bound k d C)
    (hs : ∀ z, k z ≠ 0 → ‖z‖ ≤ d)
    (hw : Weight Ω d H) (hf : Test f) :
    norm₂ (Ω * act k f - act k (Ω*f)) ≤ C * H * norm₂ (Ω*f) := by
  refine comm_norm hk (zero_lt_one.trans_le hw.scale) hK hw.cont hf
    (hf.left hw.cont) hw.nonneg ?_
  intro x z hz
  rw [abs_mul, Pi.mul_apply, abs_mul, abs_of_pos (hw.pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw.variation x z (hs z hz)) (abs_nonneg _)

/-- Square pairing used in the early energy equation. -/
def wpair (Ω f g : Field) : ℝ := pair (Ω*f) (Ω*g)

theorem weighted_top (hk : Test k) (h₁ : Bound k 1 C) (h₂ : Bound k d R)
    (hs : ∀ z, k z ≠ 0 → ‖z‖ ≤ d)
    (hw : Weight Ω d H) (hf : Test f) (ha : Coefficient a B) :
    |wpair Ω f (a * act k f)| ≤ (C + R*H) * B * area (Ω*f) := by
  have hF := hf.left hw.cont
  have hA := hF.mul ha.cont
  have he : wpair Ω f (a * act k f) =
      pair ((Ω*f)*a) (act k (Ω*f)) + pair ((Ω*f)*a) (comm k Ω f) := by
    rw [comm, pair_sub hA (hw.cont.mul (hk.act hf).cont) (hk.act hF).cont,
      add_comm, sub_add_cancel]
    simp only [wpair, pair, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm]
  have hn : norm₂ ((Ω*f)*a) ≤ B * norm₂ (Ω*f) := by
    rw [mul_comm]
    exact norm₂_product hF ha.cont ha.nonneg fun x _ => ha.bound x
  rw [he]
  refine ((abs_add_le _ _).trans (add_le_add (act_diagonal hk h₁ hF ha)
    ((pair_abs_le hA (hk.comm hw.cont hf)).trans (mul_le_mul hn
      (weighted_comm hk h₂ hs hw hf) (norm₂_nonneg _)
      (mul_nonneg ha.nonneg (norm₂_nonneg _)))))).trans_eq ?_
  rw [← norm₂_self]
  ring

end GsqgSingular.EarlyEnergy
