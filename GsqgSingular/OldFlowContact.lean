/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyPlateau
public import GsqgSingular.TrialWidthsScale

@[expose] public section

/-!
# A first contact for the profile and geometric tests

Before contact the transport is physical. The cutoff threshold depends
only on the common amplitude and width windows. In particular the clock
cannot be the first obstruction, even if a profile estimate is saturated
at the contact time itself.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Scales FrameChain LayerScale FiniteHistory RecoveryEnergy
open RecoveryEnergy.Geometry (Time Good)
open TrialUpdate (Trials)
set_option maxRecDepth 4096

theorem first_barrier {ι : Type*} [Finite ι] {R : ℝ} (hR : 0 < R)
    (E : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (E i) (Icc 0 R))
    (h₀ : ∀ i, E i 0 < 1) :
    ∃ S ∈ Ioc 0 R, (∀ i, ∀ t ∈ Ico 0 S, E i t < 1) ∧
      (∀ i, ∀ t ∈ Icc 0 S, E i t ≤ 1) ∧ (S = R ∨ ∃ i, E i S = 1) := by
  let A := ⋃ i, {t ∈ Icc 0 R | 1 ≤ E i t}
  have hA : IsCompact A := isCompact_iUnion (fun i =>
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const (hc i)) fun _ ht => ht.1)
  by_cases h : A.Nonempty
  · obtain ⟨S,hS,hmin⟩ := hA.exists_isLeast h
    obtain ⟨j,hj⟩ := mem_iUnion.mp hS
    have hs : 0 < S := hj.1.1.lt_of_ne (by
      intro he
      have hh := hj.2
      rw [← he] at hh
      exact (h₀ j).not_ge hh)
    have hlt (i : ι) (t : ℝ) (ht : t ∈ Ico 0 S) : E i t < 1 :=
      lt_of_not_ge fun hh => ht.2.not_ge (hmin (mem_iUnion.mpr
        ⟨i,⟨ht.1,ht.2.le.trans hj.1.2⟩,hh⟩))
    have hle (i : ι) : E i S ≤ 1 := by
      by_contra! hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.le
        ((hc i).mono (Icc_subset_Icc_right hj.1.2))
        (show (1:ℝ) ∈ Icc (E i 0) (E i S) from ⟨(h₀ i).le,hf.le⟩)
      have heq := ht.2.antisymm (hmin (mem_iUnion.mpr ⟨i,⟨ht.1,ht.2.trans hj.1.2⟩,he.ge⟩))
      rw [heq] at he
      exact hf.ne he.symm
    refine ⟨S,⟨hs,hj.1.2⟩,hlt,?_,Or.inr ⟨j,(hle j).antisymm hj.2⟩⟩
    intro i t ht
    rcases ht.2.eq_or_lt with rfl | hh
    · exact hle _
    exact (hlt _ _ ⟨ht.1,hh⟩).le
  · have hlt (i : ι) (t : ℝ) (ht : t ∈ Icc 0 R) : E i t < 1 :=
      lt_of_not_ge fun hh => h ⟨t,mem_iUnion.mpr ⟨i,ht,hh⟩⟩
    exact ⟨R,right_mem_Ioc.mpr hR,fun i t ht => hlt i t (Ico_subset_Icc_self ht),
      fun i t ht => (hlt i t ht).le,Or.inl rfl⟩

variable {α b B S first c C c' C' D m : ℝ} {Ω : ℕ → Schauder.Window}
    {n : ℕ} {x : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path}
    {ha : 1 < α} {hu : α < 2}

theorem current_width (hb : 0 < b) (hf : first ≤ 1)
    (hg : LayerScale.Growth b c' C' n (lengths y)) {j : ℕ} (hj : j ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) : span y first t j ≤ 1 := by
  cases j with
  | zero => exact hf
  | succ i =>
    refine (TrialWidths.width_succ_le hg (Nat.le_of_succ_le hj) ht).trans ?_
    rw [w,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hp := Real.one_le_rpow (one_lt_L hb i).le (by norm_num : 0 ≤ (9/10:ℝ))
    linarith only [hp,Real.add_one_le_exp (L b i ^ (9/10:ℝ))]

theorem clock_control (hb : 0 < b) (hf : 0 < first) (hf' : first ≤ 1)
    (hg : LayerScale.Growth b c' C' n (lengths y)) (hD : 1 ≤ D)
    (hS : S ≤ T b) (h : Bounds ha hu B S D m n x y W) :
    ∀ t ∈ Icc 0 S, controlled b first D n (lengths y)
      (strip ha hu.le B (T_pos b) n x) t := by
  intro t ht j hj v hv z _
  have ht' := Icc_subset_Icc_right hS ht
  have hδ : 0 < span y first t j := hg.width hf hj ht'
  have hw := current_width hb hf' hg hj ht'
  have hjet := h.1 t ht j hj v.reverse (by simpa) z
  have hq := strip_regular ha hu.le B (T_pos b) n x j ht'
  rw [scaled_differential hq hδ] at hjet
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hw hv) (abs_nonneg _)).trans
    (hjet.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos (Q_pos b j) D).le hD))

def clockCap (α b first c C C' D : ℝ) (n : ℕ) : ℝ :=
  FiniteHistory.threshold b first C' D (lower α b first C) (upper α b first c) n

theorem clock_inactive (hb : 0 < b) (hf : 0 < first) (hf' : first ≤ 1)
    (hg : LayerScale.Growth b c' C' n (lengths y)) (hD : 1 ≤ D)
    (hB : clockCap α b first c C C' D n < B) (hS : S ∈ Ioc 0 (T b))
    (h : Bounds ha hu B S D m n x y W) :
    physical ha hu n B x S ∧
    ∀ t ∈ Icc 0 S, Clock.h4 (Clock.transported ha hu.le B (datum n x) t) < B := by
  have h₄ (t : ℝ) (ht : t ∈ Icc 0 S) :
      Clock.h4 (Clock.transported ha hu.le B (datum n x) t) < B := by
    have ht' := Icc_subset_Icc_right hS.2 ht
    exact (h4_bound (zero_lt_one.trans_le hD) hf hg ht'
      (clock_control hb hf hf' hg hD hS.2 h t ht)
      (a := Schauder.amplitude x) (lo := lower α b first C) (hi := upper α b first c)
      (fun i => (x.2 i).property) (fun i => strip_regular ha hu.le B (T_pos b) n x i ht')
      (Clock.state ha hu.le B (datum n x) t)
      (superposition ha hu.le B (T_pos b) n x ht')).trans_lt hB
  obtain ⟨he,_,hs⟩ := Clock.true_prefix ha hu.le B hS.1 (fun t ht => (h₄ t ht).le)
  exact ⟨⟨he,hs⟩,h₄⟩

/-- The first obstruction uses the closed tests. A failure of the clock
or loss of the literal PDE cannot appear as a fourth alternative. -/
def FirstWindow (ha : 1 < α) (hu : α < 2) (B S D m : ℝ) (n : ℕ)
    (x : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) : Prop :=
  ∃ hS : S ∈ Ioc 0 (T b),
    physical ha hu n B x S ∧
    (∀ t ∈ Icc 0 S, Clock.h4 (Clock.transported ha hu.le B (datum n x) t) < B) ∧
    Bounds ha hu B S D m n x y W ∧ Plateaus ha hu B S n x y ∧ Nested ha hu B S n x y ∧
    (∀ i, ∀ t ∈ Ico 0 S, score ha hu B D m n x y W i t < 1) ∧
    (S = T b ∨ (∃ i, score ha hu B D m n x y W i S = 1) ∨
      ¬ RecoveryEnergy.Geometry.Inside ha hu B n x y ⟨S,hS.1.le,hS.2⟩)

set_option maxHeartbeats 900000 in
theorem first_window (hb : 0 < b) (hf : 0 < first) (hf' : first ≤ 1)
    (hg : LayerScale.Growth b c' C' n (lengths y)) (hD : 1 ≤ D)
    (hB : clockCap α b first c C C' D n < B)
    (hW : ModelContinuous α b n W)
    (hm : RecoveryEnergy.Margins ha hu B 0 D m n x y W)
    (hi : RecoveryEnergy.Geometry.Inside ha hu B n x y ⟨0,left_mem_Icc.mpr (T_pos _).le⟩) :
    ∃ S, FirstWindow ha hu B S D m n x y W := by
  obtain ⟨G,hGc,hG,hG'⟩ := Geometry.geometry_score ha hu B n x y hf
  let E : Index n ⊕ Unit → ℝ → ℝ := Sum.elim (score ha hu B D m n x y W) (fun _ => G)
  have hc : ∀ i, ContinuousOn (E i) (Icc 0 (T b)) := by
    rintro (i|_)
    · exact score_continuous ha hu B D m n x y hW i
    · exact hGc.continuousOn
  have h₀ : ∀ i, E i 0 < 1 := by
    rintro (i|_)
    · exact hm.strict (T_pos b).le le_rfl hf i
    · exact hG' _ hi
  obtain ⟨S,hS,hlt,hle,halt⟩ := first_barrier (T_pos b) E hc h₀
  have hbounds := bounds_of_scores (z := x) (y := y) (W := W) (n := n)
    (B := B) (D := D) (m := m) (hα := ha) (hu := hu) hS.2 hf (fun j => hle (.inl j))
  obtain ⟨hphys,h₄⟩ := clock_inactive hb hf hf' hg hD hB hS hbounds
  have ht : ∀ t ∈ Icc 0 S, ∀ h : t ∈ Icc 0 (T b), Good ha hu B n x y ⟨t,h⟩ :=
    fun t ht _ => hG _ (hle (.inr ()) t ht)
  obtain ⟨hpl,hn⟩ := Geometry.good_prefix hf hS.2 ht
  refine ⟨S,hS,hphys,h₄,hbounds,hpl,hn,fun i => hlt (.inl i),?_⟩
  rcases halt with h|⟨i|_,he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i,he⟩)
  · exact Or.inr (Or.inr (fun h => (hG' _ h).ne he))

end GsqgSingular.OldFlow
end
