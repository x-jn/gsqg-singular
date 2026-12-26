/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyOpen
public import GsqgSingular.RecoveryEnergyBarrier

@[expose] public section

/-!
# Physical recovery from larger plateaus and strict confinement

The geometric input concerns two scalar transport facts. There is no
continuity or openness hypothesis on exact support inclusions.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry

variable {α b c C first B S : ℝ} {n : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {t : Time b}

theorem inside_of_enlarged (hf : 0 < first) (hp : Enlarged hα hu B n z y t)
    (hs : Confined hα hu B n z y t) : Inside hα hu B n z y t := by
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  refine ⟨?_,hs _ hj⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := (TrialYoung.rect_mem _).mp hx
  have hr : 0 < horizontal α b first j := by
    cases j.val with
    | zero => exact div_pos (by positivity) hf
    | succ i => exact Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hδ : 0 < span y first t j :=
    width_pos hf (fun i _ => (y i).F.positive _ t.property)
  let U := {x : Point | |(coordAt first y j t x).1| < 2*horizontal α b first j ∧
    |(coordAt first y j t x).2| < 11/20}
  have ho : IsOpen U :=
    (isOpen_lt (coordAt first y j t).continuous.fst.abs continuous_const).inter
      (isOpen_lt (coordAt first y j t).continuous.snd.abs continuous_const)
  have hU : frameAt first y j t x ∈ U := by
    have he : coordAt first y j t (frameAt first y j t x) = x :=
      coord_axes (axis_unit y j t.property) hδ x
    simp only [U,mem_ofPred_eq,he]
    exact ⟨by linarith,by linarith⟩
  let f := strip hα hu.le B (T_pos b) n z j t - 1
  have hsub : Function.support f ⊆ Uᶜ := by
    intro u hu' hm
    have he : frameAt first y j t (coordAt first y j t u) = u :=
      axes_coord (axis_unit y j t.property) hδ u
    have heq := hp j hj (coordAt first y j t u) hm.1 hm.2
    rw [he] at heq
    exact hu' (sub_eq_zero.mpr heq)
  exact fun hm => closure_minimal hsub ho.isClosed_compl hm hU

theorem first_source (h : Nested hα hu B S n z y) :
    ∀ s ∈ Ioo 0 S, ∀ x ∈ cell, TrialYoung.younger hα hu.le B n z 0 s x ≠ 0 →
      |x.2| ≤ 2 * (1/16) * first :=
  fun s hs x hx hn =>
    (h.1 s (Ioo_subset_Icc_self hs) x hx hn).trans_eq (by ring)

end Geometry
open Geometry

variable {α b c C c' C' first B S k β D m K : ℝ} {n : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {W : ℕ → Path}

def Enlargement (hα : 1 < α) (hu : α < 2) (B k m β D : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) : Prop :=
  ModelContinuous α b n W ∧ Initial β m n z W ∧
  Enlarged hα hu B n z y ⟨0,left_mem_Icc.mpr (T_pos b).le⟩ ∧
  Confined hα hu B n z y ⟨0,left_mem_Icc.mpr (T_pos b).le⟩ ∧
  ∀ S, ∀ hS : S ∈ Ioc 0 (T b), physical hα hu n B z S →
    Bounds hα hu B S D m n z y W → Plateaus hα hu B S n z y →
    Nested hα hu B S n z y →
    Inputs hα hu B S k m β n z y W ∧ Confined hα hu B n z y ⟨S,hS.1.le,hS.2⟩ ∧
    (Margins hα hu B S D m n z y W → Enlarged hα hu B n z y ⟨S,hS.1.le,hS.2⟩)

theorem Enlargement.prepare (h : Enlargement hα hu B k m β D n z y W)
    (hf : 0 < first) :
    ∃ E : Fin 1 → ℝ → ℝ, Preparation hα hu B k m β D n z y W E ∧
      ∀ S ≤ T b, (∀ j, ∀ t ∈ Icc 0 S, E j t ≤ 1) →
        Plateaus hα hu B S n z y ∧ Nested hα hu B S n z y := by
  obtain ⟨hw,hi,hp,hs,hstep⟩ := h
  obtain ⟨F,hF,hgood,hstrict⟩ := geometry_score hα hu B n z y hf
  have hpass (S : ℝ) (hS : S ≤ T b) (h : ∀ t ∈ Icc 0 S, F t ≤ 1) :
      Plateaus hα hu B S n z y ∧ Nested hα hu B S n z y :=
    good_prefix hf hS (fun t ht ht' => hgood ⟨t,ht'⟩ (h t ht))
  refine ⟨fun _ => F,⟨hw,hi,fun _ => hF.continuousOn,
    fun _ => hstrict _ (inside_of_enlarged hf hp hs),?_⟩,fun s h₁ h₂ => hpass s h₁ (h₂ 0)⟩
  intro s h₁ hphys hb hE
  obtain ⟨p,q⟩ := hpass s h₁.2 (hE 0)
  obtain ⟨hdata,hsupp,hwider⟩ := hstep s h₁ hphys hb p q
  exact ⟨hdata,fun hm _ => hstrict _ (inside_of_enlarged hf (hwider hm) hsupp)⟩

theorem Later.all_bounds (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hC : C'+2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hmass : ∀ i, i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1))
    (hs : Enlargement hα hu B k m β D n z y W)
    (hS : S ∈ Ioc 0 (T b)) (hphys : physical hα hu n B z S) :
    Margins hα hu B S D m n z y W ∧
    Plateaus hα hu B S n z y ∧ Nested hα hu B S n z y := by
  obtain ⟨E,hprep,hpass⟩ := hs.prepare hf
  obtain ⟨hmarg,hE⟩ := h.all_margins hk hb hp hC hf hf' hβ hm hD hg ha hmass hprep hS hphys
  exact ⟨hmarg,hpass S hS.2 hE⟩

end GsqgSingular.RecoveryEnergy
