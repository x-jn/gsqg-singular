/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldField

@[expose] public section

/-!
# Physical conclusions for arbitrary fixed derivative order

The estimates hold in the operator norm of the Fréchet differential.
At a time when the projected input equals the observed velocity on
the square the latter itself is used in the error estimate, irrespective
of its regularity outside the square.
-/

noncomputable section
open Real Filter Set
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open Causal.Exterior Horizontal StripTimes PacketBudget

variable {α C₀ C H lo l : ℝ} {m : ℕ}

/-- A single scale threshold suffices for all derivative orders up to
50,000 times the mass, simultaneously on the whole observation rectangle. -/
theorem field_close_growing (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      0 < lam → lam ≤ exp ((2*H+1)*l) →
      ∀ f : Point → Point, EqOn (coord P []) f (box (boxSize α l)) →
      ∀ n : ℕ, (n:ℝ) ≤ 50000 * mass C l → ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
        ‖iteratedFDeriv ℝ n (speed C H lam P) z - iteratedFDeriv ℝ n f z‖ ≤
          exp (-50000*mass C l) := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [rectangle_error ha hu hC hg,scale_choice ha hu hH hC hg 0]
    with l herr hsc P lam hp hb f he n hn z hx hy
  have hN : n + 3 ≤ rounds (mass C l) := by
    have h : ((n + 3 : ℕ) : ℝ) ≤ (rounds (mass C l) : ℝ) := by
      push_cast
      linarith only [mass_ge hC.le l,hn,rounds_ge (mass C l)]
    exact_mod_cast h
  have hR := hsc.1
  have hr := box_pos α l
  have hx' : |z.1| < 5/4 * boxSize α l := by linarith
  have hy' : |z.2| < 5/4 * boxSize α l := by linarith
  have hvel := V_smooth hsc.2.2.1.pos (div_pos hp (cells_pos H l)) (degree C l) P
  have hs := stream_smooth (potential_smooth P hr)
  have heq : Synthesis.rotatedGradient (potential P) =ᶠ[𝓝 z] f := by
    filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx'),
      continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hy')] with u h₁ h₂
    have hb' : u ∈ box (boxSize α l) := mem_box_iff.mpr ⟨by linarith,by linarith⟩
    exact (ambient_potential P hr [] h₁ h₂).trans (he hb')
  rw [← (heq.iteratedFDeriv ℝ n).eq_of_nhds]
  refine (operator_compare hvel hs n (exp_pos (-100000*mass C l)).le ?_).trans ?_
  · intro w hw
    rw [ambient_potential P hr w hx' hy']
    obtain ⟨hh,hcell⟩ := hsc.2.2.2 _ hp hb
    exact (V_close P hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀
      hsc.2.2.1 (div_pos hp (cells_pos H l)) hh hcell w (by omega) hx hy).trans herr
  · have h₂ : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h₁ : (2:ℝ)^n ≤ exp (50000*mass C l) := by
      refine (pow_le_pow_left₀ zero_le_two h₂ n).trans ?_
      rwa [← Real.exp_natCast_mul,mul_one,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

theorem field_close (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      0 < lam → lam ≤ exp ((2*H+1)*l) →
      ∀ f : Point → Point, EqOn (coord P []) f (box (boxSize α l)) →
      ∀ n ≤ m, ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
        ‖iteratedFDeriv ℝ n (speed C H lam P) z - iteratedFDeriv ℝ n f z‖ ≤
          exp (-50000*mass C l) := by
  filter_upwards [field_close_growing ha hu hH hC hC₀,
    (tendsto_mass hC).eventually_ge_atTop (m:ℝ)] with l hh hm P lam hp hb f he n hn
  have h : (n:ℝ) ≤ m := by exact_mod_cast hn
  exact hh P lam hp hb f he n (by linarith only [h,hm,mass_pos C l])

def physicalPower (α C l : ℝ) := q l ^ (2003+4*C) * width α l ^ (-2*(α-1)/5)

theorem field_physical (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) {η : Field} {A : ℕ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hA : ∀ j, 0 ≤ A j)
    (hηA : ∀ j z, ‖iteratedFDeriv ℝ j η z‖ ≤ A j)
    (hηS : ∀ z : Point, 2 < |z.2| → η z = 0) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      lo/l^2 ≤ lam → lam ≤ exp ((2*H+1)*l) →
      ∀ n ≤ m, ∀ z : Point,
        ‖iteratedFDeriv ℝ n (mask η (speed C H lam P)) z‖ ≤ physicalPower α C l := by
  have hm : ∀ᶠ l : ℝ in atTop, ∀ n ∈ Finset.range (m+1), maskCost A n ≤ q l :=
    (eventually_all_finset _).mpr fun n _ => tendsto_q.eventually_ge_atTop _
  filter_upwards [hm, field_bands ha hu hH hC hC₀ hlo] with l hcost hb P lam hmin hmax n hn z
  obtain ⟨hs,hv⟩ := hb P lam hmin hmax
  have hq := q_pos l
  have hw := width_pos α l
  have hp : 0 ≤ upperPower α C l := by unfold upperPower; positivity
  refine (mask_bound hη hA hηA hηS hs hp hv n z).trans ?_
  refine (mul_le_mul_of_nonneg_right (hcost n (Finset.mem_range.mpr (by omega))) hp).trans_eq ?_
  rw [upperPower,physicalPower,← mul_assoc,mul_comm (q l),← Real.rpow_add_one hq.ne',
    show 2002+4*C+1 = 2003+4*C by ring]

variable {X : Type*} [TopologicalSpace X] {P : X → Input α C₀ l} {lam : X → ℝ}

theorem coeff_continuous (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous P) (hl : Continuous lam) {z : X → ℂ} (hz : Continuous z)
    (C H : ℝ) (n : ℤ) (j : ℕ) :
    Continuous fun t => iteratedDeriv j (coeff C H (lam t) (P t) n) (z t) :=
  sharpHat_continuous hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀
    hP (hl.div_const _) hz _ _ _ _

theorem speed_continuous (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous P) (hl : Continuous lam) {z : X → Point} (hz : Continuous z)
    (H : ℝ) (hΞ : 0 < cutoff α C C₀ l) (hlo : 0 < lo) (hmin : ∀ t, lo ≤ lam t)
    (w : List Bool) : Continuous fun t => ambient w (speed C H (lam t) (P t)) (z t) :=
  V_continuous hR (radius_pos _ _ _) (box_large ha _) (width_pos _ _) hC₀
    hP (hl.div_const _) hz _ hΞ (div_pos hlo (cells_pos H l))
    (fun t => div_le_div_of_nonneg_right (hmin t) (cells_pos _ _).le) w

theorem speed_uniform {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {L : X → Y → ℝ} {U : X → Y → Input α C₀ l} {z : X → Y → Point}
    (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous fun b : X × Y => U b.1 b.2)
    (hl : Continuous fun b : X × Y => L b.1 b.2)
    (hz : Continuous fun b : X × Y => z b.1 b.2)
    (H : ℝ) (hΞ : 0 < cutoff α C C₀ l) (hlo : 0 < lo) (hmin : ∀ t y, lo ≤ L t y)
    {η : Field} (hη : ContDiff ℝ ∞ η) (n : ℕ) (t : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ y,
      ‖iteratedFDeriv ℝ n (mask η (speed C H (L s y) (U s y))) (z s y) -
       iteratedFDeriv ℝ n (mask η (speed C H (L t y) (U t y))) (z t y)‖ < ε := by
  refine mask_local_uniform (U := fun s y => speed C H (L s y) (U s y))
    hη (fun s y => ?_) hz ?_ n t hε
  · exact V_smooth hΞ (div_pos (hlo.trans_le (hmin s y)) (cells_pos H l)) _ _
  · exact speed_continuous ha hC₀ hR hP hl hz H hΞ hlo (fun b => hmin _ _)

end GsqgSingular.PreparedOld
