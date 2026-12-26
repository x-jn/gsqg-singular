/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileInterpolation
public import GsqgSingular.EarlyKernelSpatial

@[expose] public section

/-!
# Physical evaluation of spatial derivatives and of the singular velocity

Here the input uses ordered coordinate derivatives as in the energy
bounds. The resulting Fréchet derivatives can be used directly with
the principal value operator.
-/

noncomputable section
open Set
open scoped ContDiff

namespace GsqgSingular.EarlyProfile
open GlobalEnergy (Word step axis jet SupBound)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {S : X → ℝ} {W : X → Path} {m : ℕ} {A : ℝ} {u : X → Field}

/-- Assemble the bounded linear differential from the two coordinate
directions. The induction requires no symmetry of mixed derivatives. -/
theorem CJets.of_words (h : ∀ p, ContDiff ℝ m (u p))
    (hc : ∀ w : Word, w.length ≤ m →
      Continuous (fun z : X × Point => GlobalEnergy.jet 1 w (u z.1) z.2)) :
    CJets m u := by
  induction m generalizing u with
  | zero => exact CJets.of_continuous (hc [] le_rfl)
  | succ m ih =>
    refine CJets.succ h (hc [] (Nat.zero_le _)) ?_
    have hs (i : Bool) : CJets m (fun p => step 1 i (u p)) := by
      refine ih (fun p => EarlyEnergy.step_reg (h p) i) ?_
      intro w hw
      have ht := hc (w ++ [i]) (by simp [hw])
      simp only [GlobalEnergy.jet_append] at ht
      exact ht
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Point ℝ
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let R := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Point ℝ
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hh : CJets m (fun p x => L (step 1 false (u p) x) + R (step 1 true (u p) x)) :=
      (((hs false).clm L).prod ((hs true).clm R)).post_smooth
        (g := fun z : (Point →L[ℝ] ℝ) × (Point →L[ℝ] ℝ) => z.1 + z.2)
        (contDiff_fst.add contDiff_snd)
    have he : (fun p => fderiv ℝ (u p)) =
        (fun p x => L (step 1 false (u p) x) + R (step 1 true (u p) x)) := by
      funext p x
      apply ContinuousLinearMap.ext
      intro y
      change fderiv ℝ (u p) x y =
        y.1 • step 1 false (u p) x + y.2 • step 1 true (u p) x
      simp only [step,axis,one_smul]
      rw [← map_smul,← map_smul,← map_add]
      simp
    rw [he]
    exact hh

variable {p : Y → X} {t : Y → ℝ}

theorem LocallyUniform.physical_jets (hW : LocallyUniform S W)
    (hS : ∀ a, 0 ≤ S a) (hSc : Continuous S) (hA : 0 ≤ A)
    (hc : ∀ a, Spatial (S a) (m+1) (W a))
    (hb : ∀ a, ∀ s ∈ Icc 0 (S a), SupBound 1 (m+1) (W a s) A)
    (hp : Continuous p) (ht : Continuous t) (hi : ∀ y, t y ∈ Icc 0 (S (p y))) :
    CJets m (fun y => W (p y) (t y)) := by
  refine CJets.of_words (fun y => ((hc _).1 _ (hi y)).of_le (by simp)) ?_
  intro w hw
  exact hW.ordered_physical hS hSc hA hc hb hw
    (hp.comp continuous_fst) (ht.comp continuous_fst) continuous_snd (fun z => hi z.1)

theorem LocallyUniform.physical_velocity [FirstCountableTopology Y]
    {α d : ℝ} (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hW : LocallyUniform S W) (hS : ∀ a, 0 ≤ S a) (hSc : Continuous S) (hA : 0 ≤ A)
    (hc : ∀ a, Spatial (S a) (m+1+1) (W a))
    (hb : ∀ a, ∀ s ∈ Icc 0 (S a), SupBound 1 (m+1+1) (W a s) A)
    (hp : Continuous p) (ht : Continuous t) (hi : ∀ y, t y ∈ Icc 0 (S (p y))) :
    CJets m (fun y => EarlyKernel.Kd α d (W (p y) (t y))) :=
  EarlyKernel.Kd_jets ha hu hd (hW.physical_jets hS hSc hA hc hb hp ht hi)

end GsqgSingular.EarlyProfile

