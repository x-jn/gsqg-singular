/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialField
public import GsqgSingular.TrialBarrier

@[expose] public section

/-!
# Exact identities on a physical trial prefix

The observations use centred scalars. The exterior field uses uncentred
layers and operates in physical coordinates. The identities below relate
the matrices and the rectangular plateau tests in the two conventions.
-/

noncomputable section
open Set Real
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain MovingFrame
open TrialUpdate (Trials axis axis_unit)

variable {α b first c C t S B : ℝ} {W : ℕ → Schauder.Window}
  {hα : 1 < α} {hu : α ≤ 2} {n i j : ℕ} {p : Stage b} {z : Trials W α b first c C}

theorem matrix_old (hα : 1 < α) (hu : α ≤ 2) (B : ℝ)
    (n : ℕ) (z : Trials W α b first c C) (i : ℕ) (ht : t ∈ Icc 0 (T b)) :
    Causal.Observed.matrix hα hu B (T_pos b) n z i t =
      fderiv ℝ (OldField.old α (Finset.range (i+1)) (layer hα hu B n z t)) 0 := by
  rw [Causal.Observed.matrix_speed hα hu B (T_pos b) n z i ht]
  exact congrArg (fun F : Point → Point => fderiv ℝ F 0)
    (speed_sum hα hu B n z ⟨t,ht⟩ i)

theorem matrix_at (hs : S ≤ T b) (ht : t ∈ Icc 0 S)
    (hm : EqOn p.M (Causal.Observed.matrix hα hu B (T_pos b) n z i) (Icc 0 S)) :
    fderiv ℝ (OldField.old α (Finset.range (i+1)) (layer hα hu B n z t)) 0 = p.M t :=
  (matrix_old hα hu B n z i (Icc_subset_Icc_right hs ht)).symm.trans (hm ht).symm

theorem plateau_pull {e : Point} {δ R : ℝ} {f : Field} (he : dot e e = 1)
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (h : ∀ x : Point, |x.1| ≤ R → |x.2| ≤ 1/2 → f (TrialGap.axes e δ x) = 1) :
    ∀ x ∈ OldField.rectangle e (δ*R) (δ/2), f x = f 0 := by
  have hc (x : Point) (hx : x ∈ OldField.rectangle e (δ*R) (δ/2)) : f x = 1 := by
    let y := δ⁻¹ • transpose e x
    have hxy : TrialGap.axes e δ y = x := by
      rw [TrialGap.axes_apply]
      unfold y
      rw [map_smul,rotation_transpose he,smul_inv_smul₀ hδ.ne']
    rw [← hxy]
    apply h
    · change |δ⁻¹ * (transpose e x).1| ≤ R
      rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ]
      exact hx.1
    · change |δ⁻¹ * (transpose e x).2| ≤ 1/2
      rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ]
      exact hx.2.trans_eq (by ring)
  intro x hx
  refine (hc x hx).trans (hc 0 ?_).symm
  simp only [OldField.rectangle,mem_ofPred_eq,map_zero,Prod.fst_zero,Prod.snd_zero,abs_zero]
  exact ⟨mul_nonneg hδ.le hR,by positivity⟩

theorem plateau_at (y : ℕ → Stage b) (hf : 0 < first) (hs : S ≤ T b)
    (ht : t ∈ Icc 0 S) {R : ℕ → ℝ} (hr : ∀ k ≤ n, 0 ≤ R k)
    (hp : ∀ s ∈ Icc 0 S, ∀ k ≤ n, ∀ x : Point, |x.1| ≤ R k →
      |x.2| ≤ 1/2 → strip hα hu B (T_pos b) n z k s
        (TrialGap.axes (axis y k s) (width b first (lengths y) k s) x) = 1)
    (hi : i ≤ n) :
    let r := fun k => width b first (lengths y) k t
    let g := layer hα hu B n z t
    ∀ k ∈ Finset.range (i+1), ∀ x ∈ OldField.rectangle (axis y k t) (r k * R k) (r k/2),
      g k x = g k 0 := by
  intro r g k hk x hx
  have hk' := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hi
  have ht' := Icc_subset_Icc_right hs ht
  have hd : 0 < r k := width_pos hf (fun m _ => (y m).F.positive _ ht')
  exact congrArg (Schauder.amplitude z k * ·)
    (plateau_pull (axis_unit y k ht') hd (hr k hk') (hp t ht k hk') x hx)

end GsqgSingular.TrialYoung
