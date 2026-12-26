/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldScales
public import GsqgSingular.PreparedOldGrid
public import GsqgSingular.PreparedOldWindow

@[expose] public section

/-!
# Prepared old fields at the packet scales

The cutoff and degree are fixed by the exponent α, the input
constant C₀, the mass exponent C, and the scale l. The time
parameter need not be countable. Every estimate is uniform over
the original compact input class.
-/

noncomputable section
open Real Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open Causal.Exterior Horizontal StripTimes PacketBudget

variable {α C₀ C H lo l : ℝ} {m : ℕ}

abbrev Input (α C₀ l : ℝ) :=
  Class α (width α l) C₀ (radius α 20 l) (boxSize α l)

def grid (H l : ℝ) : Capped.Grid where
  N := cells H l
  positive := by exact_mod_cast cells_pos H l

def degree (C l : ℝ) := rounds (mass C l)

def cutoff (α C C₀ l : ℝ) := xi α C (constant C₀) l

def spacing (H l lam : ℝ) := lam / (cells H l : ℝ)

def data (P : Input α C₀ l) : Jets := evalJets (potential P)

def coeff (C H lam : ℝ) (P : Input α C₀ l) (n : ℤ) :=
  sharpHat (degree C l) (cutoff α C C₀ l) (spacing H l lam) (data P) n

def stream (C H lam : ℝ) (P : Input α C₀ l) :=
  plane (degree C l) (cutoff α C C₀ l) (spacing H l lam) (potential P)

def speed (C H lam : ℝ) (P : Input α C₀ l) :=
  Synthesis.rotatedGradient (stream C H lam P)

def unitCost (α C C₀ l : ℝ) :=
  gradientUnit (constant C₀) (boxSize α l * width α l ^ (-(α-1)/2))
    (radius α 20 l) (boxSize α l) (degree C l)

theorem input_data (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hN : 3 ≤ degree C l) (P : Input α C₀ l) :
    Data (constant C₀) (boxSize α l * width α l ^ (-(α-1)/2))
      (radius α 20 l) (boxSize α l) (degree C l) (data P) :=
  class_data P hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀ hN

theorem stream_shape (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ), 0 < lam →
      ContDiff ℝ ∞ (stream C H lam P) ∧
      (∀ z, stream C H lam P (-z) = stream C H lam P z) ∧
      (∀ y, Function.Periodic (fun x => stream C H lam P (x,y)) (2*π/(spacing H l lam))) ∧
      (∀ n, ContDiff ℂ ∞ (coeff C H lam P n)) ∧
      (∀ n, 2*cutoff α C C₀ l ≤ |lam*(grid H l).freq n| → coeff C H lam P n = 0) ∧
      (∀ n y, coeff C H lam P n (y:ℝ) = ((grid H l).period:ℂ)⁻¹ *
        ∫ x in (grid H l).cell, Capped.phase (grid H l) (-n) x *
          (stream C H lam P (x/lam,y):ℂ)) := by
  filter_upwards [scale_choice ha hu hH hC (zero_lt_one.trans_le (const_ge hC₀)) 0]
    with l hs P lam hlam
  have hΞ := hs.2.2.1.pos
  have hh := div_pos hlam (cells_pos H l)
  refine ⟨plane_smooth hΞ hh _ _,plane_even (potential_even P (box_pos α l)) _ _ _,
    plane_periodic hh _ _ _,sharpHat_entire _ _ _ _,
    grid_support (grid H l) _ hΞ lam (data P),?_⟩
  intro n y
  have e := moving_inverse (grid H l) (degree C l) hΞ hlam (evalJets (potential P)) n y
  simp_rw [moving_plane] at e
  exact e

theorem field_approx (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      0 < lam → lam ≤ exp ((2*H+1)*l) →
      ∀ w : List Bool, w.length ≤ m → ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
        ‖ambient w (speed C H lam P) z - coord P w z‖ ≤ exp (-100000*mass C l) := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [scale_choice ha hu hH hC hg m,rectangle_error ha hu hC hg]
    with l hs herr P lam h₀ h₁ w hw z hx hy
  rcases hs with ⟨hR,hN,hsc,hcell⟩
  have hh := div_pos h₀ (cells_pos H l)
  obtain ⟨hhΞ,hp⟩ := hcell lam h₀ h₁
  exact (V_close P hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀
    hsc hh hhΞ hp w (by omega) hx hy).trans herr

theorem field_weight (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ {T : Type} [Nonempty T] (lam : T → ℝ),
      (∀ t, lo/l^2 ≤ lam t) → (∀ t, lam t ≤ exp ((2*H+1)*l)) →
      let W := fun n => unitCost α C C₀ l * commonWeight (cells H l) (cutoff α C C₀ l) lam n
      Summable W ∧ 2 * (∑' n, W n) ≤ upperPower α C l ∧
        ∀ (P : Input α C₀ l) t n i j, 0 < i+j → ∀ z : ℂ, ‖z‖ ≤ 2 →
          ‖mixedHat (degree C l) (cutoff α C C₀ l) (spacing H l (lam t)) (data P) n i j z‖ ≤
            W n := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [scale_choice ha hu hH hC hg 0,gradient_budget ha hu hH hC hg,
    weight_growth ha hu hH hlo hC hg,eventually_gt_atTop 0]
    with l hs hgrad hgrow hl T hT lam hmin hmax W
  rcases hs with ⟨hR,hN,hsc,hcell⟩
  obtain ⟨hw,hu'⟩ := hgrow lam hmin hmax
  have hp (t : T) := (show 0 < lo/l^2 by positivity).trans_le (hmin t)
  have hstep (t : T) := (hcell _ (hp t) (hmax t)).1
  have hunit : 0 ≤ unitCost α C C₀ l := by
    have h := ratio_nonneg hg.le (radius_pos α 20 l) (degree C l)
    have hr := box_pos α l
    have hd := width_pos α l
    unfold unitCost gradientUnit
    positivity
  refine ⟨hw.mul_left _,?_,?_⟩
  · unfold W
    rw [tsum_mul_left,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu' (mul_nonneg zero_le_two hunit)).trans hgrad
  · intro P t n i j hij z hz
    exact ((input_data ha hC₀ hR hN P).mixedHat_le hsc
      (div_pos (hp t) (cells_pos H l)).le n hij hz).trans
      (mul_le_mul_of_nonneg_left (bandHeight_le t n hstep hsc.pos.le) hunit)

theorem field0 (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ {T : Type} [Nonempty T] (lam : T → ℝ),
      (∀ t, lo/l^2 ≤ lam t) → (∀ t, lam t ≤ exp ((2*H+1)*l)) →
      ∀ (P : T → Input α C₀ l),
      let F := fun n => gradientPeak (degree C l) (cells H l) (cutoff α C C₀ l) lam
        (fun t => data (P t)) n
      Summable F ∧ (∑' n, F n) ≤ upperPower α C l ∧
        ∀ t n, ∀ z : ℂ, ‖z‖ ≤ 2 →
          |lam t*(grid H l).freq n| * ‖coeff C H (lam t) (P t) n z‖ +
            ‖deriv (coeff C H (lam t) (P t) n) z‖ ≤ F n := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [scale_choice ha hu hH hC hg 0,gradient_budget ha hu hH hC hg,
    weight_growth ha hu hH hlo hC hg,eventually_gt_atTop 0]
    with l hs hgrad hgrow hl T hT lam hmin hmax P F
  rcases hs with ⟨hR,hN,hsc,hcell⟩
  obtain ⟨hw,hu'⟩ := hgrow lam hmin hmax
  have hp (t : T) := (show 0 < lo/l^2 by positivity).trans_le (hmin t)
  have hstep (t : T) := (hcell _ (hp t) (hmax t)).1
  have hpositive (t : T) := (div_pos (hp t) (cells_pos H l)).le
  have hData (t : T) := input_data ha hC₀ hR hN (P t)
  obtain ⟨hs₁,hs₂⟩ := peak_sum hData hsc hpositive hstep hw hu'
  refine ⟨hs₁,hs₂.trans hgrad,?_⟩
  intro t n z hz
  rw [← mesh_freq]
  exact peak_dominates hData hsc hpositive hstep n t hz

theorem field_bands (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      lo/l^2 ≤ lam → lam ≤ exp ((2*H+1)*l) →
      ContDiff ℝ ∞ (speed C H lam P) ∧
      ∀ w : List Bool, ∀ z : Point, |z.2| ≤ 2 →
        ‖ambient w (speed C H lam P) z‖ ≤ upperPower α C l := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [scale_choice ha hu hH hC hg 0,gradient_budget ha hu hH hC hg,
    weight_growth ha hu hH hlo hC hg,eventually_gt_atTop 0]
    with l hs hgrad hgrow hl P lam hmin hmax
  rcases hs with ⟨hR,hN,hsc,hcell⟩
  let L : Unit → ℝ := fun _ => lam
  obtain ⟨hw,hu'⟩ := hgrow L (fun _ => hmin) (fun _ => hmax)
  have hp := (show 0 < lo/l^2 by positivity).trans_le hmin
  have hh := div_pos hp (cells_pos H l)
  have hstep (t : Unit) : L t/(cells H l:ℝ) ≤ xi α C (constant C₀) l :=
    (hcell _ hp hmax).1
  have he := (input_data ha hC₀ hR hN P).unit_nonneg
  refine ⟨V_smooth hsc.pos hh _ _,?_⟩
  intro w z hy
  refine (V_bound P hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀ hN hsc hh
    (hw.mul_left (2*unitCost α C C₀ l)) ?_ w hy).trans ?_
  · intro n
    have he' := bandHeight_le () n hstep hsc.pos.le
    exact mul_le_mul (le_mul_of_one_le_left he one_le_two) he'
      (bandHeight_nonneg _ hh.le _) (mul_nonneg zero_le_two he)
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hu' (mul_nonneg zero_le_two he)).trans hgrad

end GsqgSingular.PreparedOld
