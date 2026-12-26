/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPhysical
public import GsqgSingular.PreparedOldLocalized

@[expose] public section

/-!
# The projected old field on the early interval

Joint continuity of every spatial derivative is obtained from the
continuity of the finite exterior preparation. The bound involves the
power 2003 + 4 C from the physical estimate. At a point where the
projection agrees with an observed field, regularity of that field
outside the square is irrelevant.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.EarlyEnergy.Old
open StripTimes (q q_pos q_ge_one width width_pos)
open PacketBudget (boxSize box_pos mass)
open EarlyProfile (CJets Spatial)

variable {α C C₀ H l lo S : ℝ} {m : ℕ} {X : Type*} [TopologicalSpace X]

theorem cjets {P : X → PreparedOld.Input α C₀ l} {L : X → ℝ}
    (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : Continuous P) (hL : Continuous L) (H : ℝ)
    (hΞ : 0 < PreparedOld.cutoff α C C₀ l) (hlo : 0 < lo) (hmin : ∀ t, lo ≤ L t)
    (m : ℕ) :
    CJets m (fun t => PreparedOld.localized C H (L t) (P t)) := by
  refine ⟨fun t => (PreparedOld.localized_smooth H hΞ (hlo.trans_le (hmin t)) (P t)).of_le
    (by simp),?_⟩
  intro n _
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hu := PreparedOld.speed_uniform
    (U := fun p : X × Point => fun _ : Unit => P p.1)
    (L := fun p : X × Point => fun _ : Unit => L p.1)
    (z := fun p : X × Point => fun _ : Unit => p.2)
    ha hC₀ hR (hP.comp continuous_fst.fst) (hL.comp continuous_fst.fst)
    continuous_fst.snd H hΞ hlo (fun p _ => hmin p.1)
    PreparedYoung.window_smooth n p hε
  filter_upwards [hu] with r hr
  rw [dist_eq_norm]
  exact hr ()

theorem spatial {P : ℝ → PreparedOld.Input α C₀ l} {L : ℝ → ℝ}
    (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hP : ContinuousOn P (Icc 0 S)) (hL : ContinuousOn L (Icc 0 S)) (H : ℝ)
    (hΞ : 0 < PreparedOld.cutoff α C C₀ l) (hlo : 0 < lo)
    (hmin : ∀ t ∈ Icc 0 S, lo ≤ L t) (m : ℕ) :
    Spatial S m (fun t => PreparedOld.localized C H (L t) (P t)) :=
  EarlyProfile.spatial_iff.mpr (cjets (P := fun r : Icc 0 S => P r)
    (L := fun r : Icc 0 S => L r) ha hC₀ hR
    (hP.comp_continuous continuous_subtypeVal fun r => r.property)
    (hL.comp_continuous continuous_subtypeVal fun r => r.property)
    H hΞ hlo (fun t => hmin t t.property) m)

theorem inside (P : PreparedOld.Input α C₀ l) {V : Point → Point}
    (hV : EqOn (Causal.Exterior.coord P []) V (Causal.Exterior.box (boxSize α l)))
    (hR : 2 ≤ boxSize α l) {x : Point} (hx : |x.1| ≤ boxSize α l) (hy : |x.2| ≤ 2) :
    ContDiffAt ℝ ∞ V x := by
  have hr := box_pos α l
  have h₁ : |x.1| < 5/4 * boxSize α l := by linarith
  have h₂ : |x.2| < 5/4 * boxSize α l := by linarith
  refine (PreparedOld.stream_smooth (PreparedOld.potential_smooth P hr)).contDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds h₁),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h₂)] with y h₁' h₂'
  have hb : y ∈ Causal.Exterior.box (boxSize α l) :=
    Causal.Exterior.mem_box_iff.mpr ⟨by linarith,by linarith⟩
  exact ((PreparedOld.ambient_potential P hr [] h₁' h₂').trans (hV hb)).symm

def field (p : Tuning) (H : ℝ) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (L : ℝ → ℝ) : Velocity :=
  fun t => PreparedOld.localized p.C H (L t) (P t)

structure Data (p : Tuning) (H S : ℝ) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (L : ℝ → ℝ) : Prop where
  physical : Stream.Old p l S (field p H P L)
  cutoff : 0 < PreparedOld.cutoff p.α p.C C₀ l
  freq : ∀ t ∈ Icc 0 S, 0 < L t
  comparison : ∀ t ∈ Icc 0 S, ∀ V : Point → Point,
    EqOn (Causal.Exterior.coord (P t) []) V (Causal.Exterior.box (boxSize p.α l)) →
    ∀ x ∈ strip (boxSize p.α l), band x → ∀ j,
      AtPoint p.m x (coord (V-field p H P L t) j) (exp (-50000*p.M l))

theorem data {p : Tuning} (hH : 0 ≤ H) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo)
    (hB : 2003+4*p.C ≤ p.B) :
    ∀ᶠ l : ℝ in atTop, ∀ S, ∀ P : ℝ → PreparedOld.Input p.α C₀ l, ∀ L : ℝ → ℝ,
      ContinuousOn P (Icc 0 S) → ContinuousOn L (Icc 0 S) →
      (∀ t ∈ Icc 0 S, L t ∈ Icc (lo/l^2) (exp ((2*H+1)*l))) →
      Data p H S P L := by
  have hC := zero_lt_one.trans_le p.mass
  have hg := zero_lt_one.trans_le (PreparedOld.const_ge hC₀)
  filter_upwards [eventually_gt_atTop 0,
    PreparedOld.scale_choice p.lower p.upper hH hC hg p.m,
    PreparedOld.localized_estimate p.lower p.upper hH hC hC₀ hlo p.m,
    PreparedOld.field_close p.lower p.upper hH hC hC₀ p.m]
    with l hl hs hb hc S P L hP hL hfreq

  have hmin : 0 < lo/l^2 := by positivity
  have hpos (t : ℝ) (ht : t ∈ Icc 0 S) := hmin.trans_le (hfreq t ht).1
  have hΞ : 0 < PreparedOld.cutoff p.α p.C C₀ l := hs.2.2.1.pos
  have hcost : PreparedOld.physicalPower p.α p.C l ≤ p.B₀ l :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hB)
      (Real.rpow_nonneg (width_pos _ _).le _)
  refine ⟨⟨spatial p.lower hC₀ hs.1 hP hL H hΞ hmin (fun t ht => (hfreq t ht).1) _,
    ?_,fun t ht => PreparedOld.localized_odd H hΞ (hpos t ht) (P t)⟩,hΞ,hpos,?_⟩
  · intro t ht j
    have hreg : ContDiff ℝ p.m (field p H P L t) :=
      (PreparedOld.localized_smooth H hΞ (hpos _ ht) (P t)).of_le (by simp)
    exact (Cb.of_field hreg (fun n hn z =>
      (hb (P t) (L t) (hfreq _ ht).1 (hfreq _ ht).2 n hn z).trans hcost) j).bound

  intro t ht V hv x hx hband j
  have hy : |x.2| ≤ 2 := by linarith only [hband.2]
  have hv₀ : ContDiffAt ℝ p.m V x := (inside (P t) hv hs.1 hx hy).of_le (by simp)
  have hv₁ : ContDiffAt ℝ p.m (PreparedOld.speed p.C H (L t) (P t)) x :=
    ((PreparedOld.solenoidal H hΞ (hpos _ ht) _).smooth.of_le (by simp)).contDiffAt
  exact AtPoint.of_mask hband
    (fun y h₁ h₂ => PreparedOld.localized_core _ _ _ _ y (by linarith) (by linarith))
    hv₀ hv₁
    (fun n hn => hc (P t) (L t) (hpos _ ht) (hfreq _ ht).2 V hv n hn x hx hy) j

end GsqgSingular.EarlyEnergy.Old
