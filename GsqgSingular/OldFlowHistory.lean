/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTransport
public import GsqgSingular.OldFlowNesting
public import GsqgSingular.TrialYoung
public import GsqgSingular.CausalObserved
public import GsqgSingular.RecoveryEnergyBasic

@[expose] public section

/-!
# Closed support of the physical younger scalar

A closed support localized in the quotient has a short lift in the
plane. The physical-prefix assumption removes the auxiliary clock, and
every term in the finite younger sum then uses the same path budget.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain FiniteHistory LayerScale
open TrialUpdate (Trials)
open GsqgSingular.Quotient (project project_quotient project_eq_iff exists_cell project_lattice)
set_option maxRecDepth 4096

variable {α b first B S c C a v D t R : ℝ} {hα : 1 < α} {hu : α < 2}
    {n i : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b} {M : ℝ → Mat} {F : Frame (T b) M} {x : Point}

theorem initial_lift {f : Field} (hp : Periodic f)
    (h : ∀ x ∈ cell, f x ≠ 0 → PV.radius x ≤ R)
    (hx : x ∈ tsupport f) : ∃ n : Mode, PV.radius (x+lattice n) ≤ R := by
  let A := cell ∩ {p | PV.radius p ≤ R}
  have hc : IsCompact A :=
    (show IsCompact cell from isCompact_Icc).inter_right
      (isClosed_le PV.radius_continuous continuous_const)
  have hd := (hc.image project_quotient.continuous).isClosed.preimage
    project_quotient.continuous
  have hsub : Function.support f ⊆ project ⁻¹' (project '' A) := by
    intro u hu
    obtain ⟨p,hp',k,rfl⟩ := exists_cell u
    exact ⟨p,⟨hp',h p hp' (by rwa [Function.mem_support,hp] at hu)⟩,
      by rw [map_add,project_lattice,add_zero]⟩
  obtain ⟨u,hu,he⟩ := closure_minimal hsub hd hx
  obtain ⟨k,hk⟩ := (project_eq_iff u x).mp he
  exact ⟨k,by rw [hk,add_comm x,sub_add_cancel]; exact hu.2⟩

/-- Only the strict support in one physical cell needs to be estimated.
No statement about the boundary of the cell is assumed. -/
def Starts (n : ℕ) (z : Trials W α b first c C) : Prop :=
  ∀ i < n, ∀ x ∈ cell, (Schauder.profile z (i+1)).val x ≠ 0 →
    PV.radius x ≤ initialRadius α b i

theorem Starts.of_square
    (h : ∀ i < n, ∀ x ∈ cell, (Schauder.profile z (i+1)).val x ≠ 0 →
      ‖x‖ ≤ w b i*bareRadius α (L b i) (Q b (i+1))) : Starts n z := by
  intro i hi x hx hn
  exact (normE_le_norm x).trans ((mul_le_mul_of_nonneg_left (h i hi x hx hn)
    zero_le_two).trans_eq (by unfold initialRadius; ring))

theorem younger_support (h : x ∈ tsupport (TrialYoung.younger hα hu.le B n z i t)) :
    ∃ j, i ≤ j ∧ j < n ∧ x ∈ tsupport (strip hα hu.le B (T_pos b) n z (j+1) t) := by
  let f := strip hα hu.le B (T_pos b) n z
  let A := fun r => tsupport (f (i+r+1) t)
  have hd : IsClosed (⋃ r ∈ Finset.range (n-i), A r) :=
    isClosed_biUnion_finset fun _ _ => isClosed_tsupport _
  have hsub : Function.support (TrialYoung.younger hα hu.le B n z i t) ⊆
      ⋃ r ∈ Finset.range (n-i), A r := by
    intro y hy
    by_contra hn
    apply hy
    change (∑ r ∈ Finset.range (n-i), Schauder.amplitude z (i+r+1) * f (i+r+1) t y) = 0
    refine Finset.sum_eq_zero fun r hr => ?_
    have hm : y ∉ A r := fun h' => hn (mem_iUnion₂.mpr ⟨r,hr,h'⟩)
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hm)
  obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp (closure_minimal hsub hd h)
  have h₁ := Finset.mem_range.mp hr
  exact ⟨i+r,by omega,by omega,hx⟩

def TailSpeed (hα : 1 < α) (hu : α < 2) (B S D : ℝ)
    (n : ℕ) (z : Trials W α b first c C) (y : ℕ → Stage b) : Prop :=
  ∀ i < n, ∀ t ∈ Icc 0 S, ∀ u : Point,
    PV.radius (Clock.physicalVelocity hα hu.le B (datum n z) t u -
      Causal.Observed.speed hα hu.le B (T_pos b) n z i t u) ≤
      width b first (lengths y) (i+1) t * Q b (i+1)^(D+4)

def Confines (hα : 1 < α) (hu : α < 2) (B S : ℝ)
    (n : ℕ) (z : Trials W α b first c C) (y : ℕ → Stage b)
    (i : ℕ) (F : Frame (T b) M) (v a : ℝ) : Prop :=
  Supports F v (L b i) a S (Causal.Observed.speed hα hu.le B (T_pos b) n z i)
    ((y i).F.δ (w b i)) (allowance (L b i))

theorem Confines.younger (h : Confines hα hu B S n z y i F v a)
    (hp : physical hα hu n B z S) (hs : S ≤ T b) (hx : Starts n z)
    (hm : Antitone (initialRadius α b))
    (hE : T b * Q b (i+1)^(D+4) ≤ allowance (L b i)/2)
    (hR : 2*bareRadius α (L b i) (Q b (i+1)) ≤ allowance (L b i)/2)
    (hv : TailSpeed hα hu B S D n z y)
    (ht : t ∈ Icc 0 S) (hy : x ∈ tsupport (TrialYoung.younger hα hu.le B n z i t)) :
    ∃ k : Mode, Inside F v (L b i) a t (x+lattice k) := by
  obtain ⟨j,hij,hjn,hx'⟩ := younger_support (hu := hu) hy
  have hq := rpow_pos_of_pos (Q_pos b (i+1)) (D+4)
  have he := (mul_le_mul_of_nonneg_right hs hq.le).trans hE
  have hV := hv i (hij.trans_lt hjn)
  let g := Schauder.profile z (j+1)
  refine Supports.passive hα hu.le (T_pos b) (datum n z) g h hs
    (RecoveryEnergy.physical_threshold hp) hq.le hV he ?_
    ⟨t,Icc_subset_Icc_right hs ht⟩ ht.2 hx'
  intro u hu'
  obtain ⟨k,hk⟩ := initial_lift g.regular.2 (hx j hjn) hu'
  refine ⟨k,?_⟩
  rw [Frame.δ,(y i).F.g_zero,div_one,div_le_iff₀ (w_pos _ _)]
  exact (hk.trans (hm hij)).trans (mul_le_mul_of_nonneg_right hR (w_pos _ _).le)

end GsqgSingular.OldFlow
end
