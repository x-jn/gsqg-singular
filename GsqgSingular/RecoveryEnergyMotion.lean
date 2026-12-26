/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyZone
public import GsqgSingular.RecoveryEnergyYoung
public import GsqgSingular.TrialWidthsFixed

@[expose] public section

/-!
# The packet motion needed for an exact plateau

The older velocity is controlled by its actual exterior realization.
All younger terms are estimated using the jet tests of the finite row.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open MovingFrame Real

variable {α b c C c' C' first β D m B S τ : ℝ} {Ω : ℕ → Window}
  {n i : ℕ} {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {W : Path}

def outerRadius (α b : ℝ) (i : ℕ) := localWidth α b i * Q b (i+1)^1000

theorem shear_admissible (hb : 1 ≤ b) (hC : 4*C ≤ b)
    {p : Stage b} (h : p.admissible c C τ i)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    |shear (p.M t) (p.F.e t)| ≤ Q b (i+1)^4 := by
  have hle : H b i ≤ H b (i+1) :=
    (le_mul_of_one_le_left (H_pos b i).le (one_le_Q b (i+1))).trans_eq (H_succ b i).symm
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (h.size t ht)) (H_pos _ _)
  refine (Stretch.shear_opNorm _ (p.F.unit _ ht)).trans ?_
  refine le_trans ?_ (shear_cost hb hC i)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.size _ ht).trans (mul_le_mul_of_nonneg_left hle hc))
    (by norm_num)

theorem localCut_le_outerRadius (hα : 1 < α) (b : ℝ) (i : ℕ) :
    localCut α b i ≤ outerRadius α b i := by
  have ha := zero_lt_one.trans hα
  have hw : 1 ≤ localWidth α b i := Real.one_le_exp (by positivity)
  exact (Real.rpow_le_self_of_one_le hw (by linarith : 1-(α-1)/20 ≤ 1)).trans
    (le_mul_of_one_le_right (localWidth_pos _ _ _).le (one_le_pow₀ (one_le_Q _ _)))


theorem outer_small (hα : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (V : Point → Point),
      OldField.Realized α (localWidth α b i) (localCut α b i) (outerRadius α b i) V →
      ∀ x : Point, |x.1| < localZone α b i → |x.2| < 13/20 → ‖V x‖ ≤ tiny b i := by
  obtain ⟨A,hA,h⟩ := OldField.admissible hα hu
  have hα' := zero_lt_one.trans hα
  filter_upwards [width_wins hα' (by linarith : 0 < (α-1)/2) hA 2] with b hw
  intro i V hV x hx hy
  obtain ⟨δ,ν,ρ,H,e,M,J,g,r,b₀,l,u,f,hg,hδ,he,hf,hν,ho,hbox,hs,ht,hm,hv⟩ := hV
  have hd := localCut_le_outerRadius hα b i
  have hcut := cutoff_one hα hu b i
  have ha := h hg (localWidth_pos α b i) (localCut_pos α b i) hd hδ he hf hν ho hbox hs ht hm
  rw [← hv] at ha
  have h1 : |x.1| ≤ localCut α b i :=
    hx.le.trans (Real.rpow_le_self_of_one_le hcut (by norm_num))
  have hm' : x ∈ Causal.Exterior.box (outerRadius α b i) :=
    Causal.Exterior.mem_box_iff.mpr ⟨by linarith only [h1,hcut,hd],by linarith only [hy,hcut,hd]⟩
  have hh : ‖V x‖ ≤ localWidth α b i ^ (-(α-1)/2) * A := by
    refine (PV.norm_le_radius (V x)).trans ?_
    simpa only [Causal.Exterior.within,Causal.Exterior.fieldBounds,List.length_nil,zero_add,
      pow_one,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,pow_zero,div_one] using ha.bound [] x hm'
  refine hh.trans ?_
  rw [neg_div,Real.rpow_neg (localWidth_pos _ _ _).le,tiny,inv_mul_le_iff₀
    (Real.rpow_pos_of_pos (localWidth_pos _ _ _) _),← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (Q_pos _ _) _)]
  exact hw i


/-- Input required only of the assigned local profile. Its rate is
the actual matched amplitude divided by the current width to power α. -/
def Motion (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) (W : Path) (S : ℝ) : Prop :=
  (∀ x : Point, |x.1| < localZone α b i → |x.2| < 14/25 →
    (Schauder.profile z (i+1)).val (w b i • x) = 1) ∧
  (∀ t ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W t)) ∧
  ∃ v : ℝ → ℝ, OldFlow.Budget v 0 S ∧ (∫ s in (0:ℝ)..S, v s) ≤ 1/200 ∧
    ∀ᵐ t, t ∈ Ioo 0 S → ∀ x : Point, |x.1| < localZone α b i → |x.2| < 13/20 →
      ‖packetDrift z y i t (W t) x‖ ≤ Q b (i+1)^4 ∧
      |(packetDrift z y i t (W t) x).2| ≤ v t

theorem packet_test (hb : 1 ≤ b) (hC : 4*C' ≤ b)
    (hS : S ≤ T b) (had : (y i).admissible c' C' τ i)
    (ho : ∀ (i : ℕ) (V : Point → Point),
      OldField.Realized α (localWidth α b i) (localCut α b i) (outerRadius α b i) V →
      ∀ x : Point, |x.1| < localZone α b i → |x.2| < 13/20 → ‖V x‖ ≤ tiny b i)
    (hr : ∀ t ∈ Icc 0 S,
      OldField.Realized α (localWidth α b i) (localCut α b i) (outerRadius α b i)
        (TrialYoung.outer hα hu B n i (localCut α b i) z (y i) t))
    (hm : Motion z y i W S) :
    PacketTest hα hu B S n z y i W := by
  obtain ⟨h₀,hW,v,hv,hv',h⟩ := hm
  refine ⟨h₀,hW,v,hv,hv',?_⟩
  filter_upwards [h] with t ht htime
  have htime' := Ioo_subset_Icc_self htime
  refine ⟨shear_admissible hb hC had (Icc_subset_Icc_right hS htime'),?_⟩
  intro x hx hy
  exact ⟨ho i _ (hr t htime') x hx hy,ht htime x hx hy⟩

end Geometry
end GsqgSingular.RecoveryEnergy
