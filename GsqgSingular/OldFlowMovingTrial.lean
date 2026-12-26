/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMoving
public import GsqgSingular.OldFlowSpread

@[expose] public section

/-!
# Successor observations on the measured finite history
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open Causal.Observed (comparison matrix speed)
open OldField (rowVelocity β₁)
open FirstProfile (harmonic)
open GraphLevel (signedDensity)
set_option maxRecDepth 4096

variable {α c e m A K₀ : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 950000 in
theorem moving_trial (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hm : 1 ≤ m)
    (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀)
    (C C' P : ℝ) (p : ℕ) :
    ∃ N Y : ℝ, 0 ≤ N ∧ 0 < Y ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {first B c' S J K D : ℝ} {n : ℕ} {Ω : ℕ → Schauder.Window}
        {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path},
        0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
        LayerScale.Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → RecoveryEnergy.Plateaus ha hu B S n z y →
        RecoveryEnergy.Bounds ha hu B S D m n z y W →
        ∀ i, i+1 ≤ n → EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S) →
        ∀ {u : ℝ → ℂ} {f κ μ a : ℝ} {s : ℝ → ℝ},
          let ν := (y i).speed α i
          let l := L b (i+1)
          let q := Q b (i+1)
          Band.SmoothWave e φ (α-1) κ μ u → Band.JetBound e u 1 A →
          FrameBounds (y i).F (y (i+1)).F a l q J f K s ν → Range K l q (Q b (i+2)) (T b) →
          Chart e φ u κ K₀ l q a S (comparison α b i) f s (W i) →
          Spread ha hu B S N Y (β₁ α (harmonic κ (signedDensity φ) u)) n z y (i+1)
            (y i).F (w b i) a f s ν (OldField.strip φ) (q^p) := by
  obtain ⟨N,Y,hN,hY,_,htrans⟩ := OldField.transition ha hu hc hm he he' hp C C' P A p
  refine ⟨_,Y,movingCost.nonneg hN.le hK₀,hY,?_⟩
  filter_upwards [htrans,eventually_all_L (eventually_ge_atTop (16*A))] with b h hA'
  intro first B c' S J K D n Ω z y W hf hf' hfloor hg ham hS hflat hbounds
    i hi hM u f κ μ a s ν l q hw hj hF hr hchart
  have hleft := prefix_of_plateaus hflat hf hf' hi
  have hh := h first hf hfloor Ω z B n y hg ham hS le_rfl hbounds i hi hleft
  have hν (t : ℝ) (ht : t ∈ Icc 0 (T b)) : 0 ≤ ν t :=
    (TimeChange.speed_pos α (H_pos b (i+1))
      ((y i).F.positive _ (right_mem_Icc.mpr (T_pos b).le)) ((y i).F.positive _ ht)).le
  have hentry (t : ℝ) (ht : t ∈ Icc 0 S) {ξ r E : ℝ}
      (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hr₂ : r*(8*A) ≤ 1/2) (hE : 0 ≤ E)
      (htest : OldField.Tested e φ u ξ r E (W i t) (comparison α b i)) :
      let Y₁ := harmonic ξ (signedDensity φ) u
      let Y₀ := harmonic κ (signedDensity φ) u
      let H := mismatch q (ν t) N (E+r^2)
      let V := speed ha hu.le B (T_pos b) n z (i+1)
      let U := rowVelocity ha hu B n z y (i+1)
      OldField.Harmonic Y ξ Y₁ ∧ |β₁ α Y₁ - β₁ α Y₀| ≤ N*|ξ-κ| ∧
      ∀ Z : Velocity, Z = V ∨ Z = U → ∀ x : Point, ‖x‖ ≤ q^p → |x.2| ≤ 1/4 →
        Defect α (ν t) r H H (OldField.strip φ) Y₁ ((y i).F.residual (w b i) Z t) x := by
    intro Y₁ Y₀ H V U
    have hM' : ‖matrix ha hu.le B (T_pos b) n z i t - (y i).M t‖ ≤
        2*FirstStretch.error (L b i) := by
      rw [hM ht,sub_self,norm_zero,FirstStretch.error]
      positivity
    have hconv (Z : Velocity) (hZ : Z = V ∨ Z = U) :=
      hh t ht hM' (V := Z t) (hZ.imp (fun h => congrFun h t) (fun h => congrFun h t))
        hw hj (hchart.1 t ht).1 (hchart.1 t ht).2 hr₀ hr₁ hr₂ hE htest
    have hraw := hconv V (Or.inl rfl)
    refine ⟨hraw.1,hraw.2.1,?_⟩
    intro Z hZ x hx hy
    exact (hconv Z hZ).2.2 x hx hy
  obtain ⟨ξ,hξ⟩ := hchart.approximation hF hr hS hν hN.le hK₀ hA (hA' _)
    (one_le_pow₀ (one_le_Q _ _) (n := p))
    (U := speed ha hu.le B (T_pos b) n z (i+1)) (V := rowVelocity ha hu B n z y (i+1))
    (w := w b i) (Y := Y) (α := α) hentry
  exact ⟨ξ,fun t => harmonic (ξ t) (signedDensity φ) u,hξ⟩

end GsqgSingular.OldFlow
end
