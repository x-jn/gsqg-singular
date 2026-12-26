/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowContact

@[expose] public section

/-!
# Reduction to the moving profiles at the contact time

An obstruction is a concrete equality in one of the profile estimates
or a point at which a transported plateau has failed to extend. The exact
first profile and strict support estimate exclude every other case.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Scales FrameChain LayerScale FiniteHistory RecoveryEnergy
open RecoveryEnergy.Geometry (Time Confined Enlarged inside_of_enlarged)
open TrialUpdate (Trials axis)

variable {α b B S first c C D m β : ℝ} {Ω : ℕ → Schauder.Window}
    {n : ℕ} {x : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path}
    {ha : 1 < α} {hu : α < 2} {g p : Path}

def Obstruction (ha : 1 < α) (hu : α < 2) (B S D m : ℝ) (n : ℕ)
    (x : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) (i : ℕ) : Prop :=
  (∃ v : List Bool, v.length ≤ 4 ∧ jetScore ha hu B D n x y (i+1) v S = 1) ∨
  boxScore ha hu B m n x y W i S = 1 ∨
  ∃ z : Point, |z.1| < 2*GlobalEnergy.testRadius α b i ∧ |z.2| < 11/20 ∧
    strip ha hu.le B (T_pos b) n x (i+1) S
      (TrialGap.axes (axis y (i+1) S) (span y first S (i+1)) z) ≠ 1

set_option maxHeartbeats 650000 in
theorem FirstWindow.latest (h : FirstWindow ha hu B S D m n x y W)
    (hb : 40 ≤ b) (hf : 0 < first) (hD : β+3 ≤ D)
    (hs : RecoveryEnergy.Seed ha hu B S β n x g p) (hg : ∀ z : Point, |z.2| < 11/20*first → g S z = 1)
    (hc : ∀ t : Time b, t.val ≤ S → Confined ha hu B n x y t) :
    S = T b ∨ ∃ i < n, Obstruction ha hu B S D m n x y W i := by
  obtain ⟨hS,hp,_,_,_,_,_,halt⟩ := h
  have ht := right_mem_Icc.mpr hS.1.le
  have ht' : S ∈ Icc 0 (T b) := ⟨hS.1.le,hS.2⟩
  rcases halt with h|⟨⟨⟨j,hj⟩,v⟩|i,he⟩|hne
  · exact Or.inl h
  · have hv := GlobalEnergy.mem_words.mp v.property
    change jetScore ha hu B D n x y j v.val S = 1 at he
    cases j with
    | zero =>
      have hj₀ : JetMargin (span y first S 0) (strip ha hu.le B (T_pos b) n x 0 S)
          (Q b 0 ^ D) := (hs.margin hp hf hS.2 hb hD ht).1
      have hle := jetScore_le (hu := hu) (y := y) (j := 0) (first := first) ht' hf hj₀ hv
      exact False.elim ((hle.trans_lt (by norm_num : (1:ℝ)/2 < 1)).ne he)
    | succ i => exact Or.inr ⟨i,Nat.lt_of_succ_lt_succ hj,Or.inl ⟨v.val,hv,he⟩⟩
  · exact Or.inr ⟨i.val,i.isLt,Or.inr (Or.inl he)⟩
  · right
    by_contra hfail
    apply hne
    refine inside_of_enlarged hf ?_ (hc _ le_rfl)
    intro j hj z hz hz'
    cases j with
    | zero =>
      change strip ha hu.le B (T_pos b) n x 0 S (TrialGap.axes (1,0) first z) = 1
      rw [hs.exact hp hf hS.2 ht]
      exact hg _ (Geometry.first_coordinate hf hz')
    | succ i =>
      by_contra hne'
      exact hfail ⟨i,hj,Or.inr (Or.inr ⟨z,hz,hz',hne'⟩)⟩

end GsqgSingular.OldFlow
end
