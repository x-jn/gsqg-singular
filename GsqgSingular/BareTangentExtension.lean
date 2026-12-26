/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentCenterBudget
public import GsqgSingular.OldFieldRows
public import GsqgSingular.TrialWidthsOld

@[expose] public section

/-!
# The actual old exterior and shear on a prefix

The matrix identity at the origin concerns the old layers only.
The younger tail contributes its far velocity with no affine subtraction.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open MovingFrame Scales FrameChain LayerScale TrialWidths TrialYoung
open Causal.Observed (matrix matrix_speed)
open OldField (rowVelocity PlateauPrefix prefix_layers)
open Causal.Exterior (Admissible)

variable {α b D d R A c : ℝ}

theorem exterior_value {f : Point → Point} (h : Admissible α D A d R f)
    (hR : 0 ≤ R) (x : Point) (hx : ‖x‖ ≤ R) :
    ‖f x‖ ≤ D^(-(α-1)/2) * A := by
  have hm : x ∈ Causal.Exterior.box R := mem_closedBall_zero_iff.mpr (by linarith)
  refine (PV.norm_le_radius _).trans ?_
  simpa [Causal.Exterior.within,Causal.Exterior.fieldBounds] using h.bound [] x hm

theorem eventually_exterior (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (C C' floor : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → L b 0 ^ (-floor) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : TrialUpdate.Trials W α b first c C)
        (B : ℝ) (n : ℕ) (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first (lengths y) j) →
        S ≤ T b → 1 ≤ R → ∀ i ≤ n,
        PlateauPrefix ha hu B n z y i R S →
        ∀ t ∈ Icc 0 S, (y i).M t = matrix ha hu.le B (T_pos b) n z i t →
        let q := Q b (i+1)
        let D := exp (α/100 * √(L b i))
        let d := Causal.Observed.cutoff α b i
        let U := rowVelocity ha hu B n z y i
        |shear ((y i).M t) ((y i).F.e t)| ≤ q^4 ∧
          Admissible α D A d (D*q^1000) ((y i).F.residual (w b i) U t) := by
  obtain ⟨A,hA,had⟩ := OldField.admissible ha hu
  obtain ⟨K,_,hgev⟩ := OldField.old_gevrey ha hu
  have ha' := zero_lt_one.trans ha
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop 1,OldField.eventually_room ha hu 0,
    eventually_width ha' floor C',eventually_tail ha' hc C floor,eventually_fits ha hu,
    OldField.eventually_budget ha hu,OldField.eventually_Q (32*K^2)]
    with b hb hr hw ht hfits hd hK
  intro first hf hfloor W z B n y c' R S hg he hS hR i hi hp t hts hM q D d U
  have ht' := Icc_subset_Icc_right hS hts
  let t' : Icc 0 (T b) := ⟨t,ht'⟩
  have hs := hw first hf hfloor hg
  have hm := ht first hfloor W z n
  obtain ⟨hl,_⟩ := prefix_layers ha hu hb hf hg hs he hS hR (hr R) hi hp hts
  have hder : fderiv ℝ (OldField.old α (Finset.range (i+1)) (layer ha hu.le B n z t)) 0 =
      (y i).M t := by
    change fderiv ℝ (OldField.old α (Finset.range (i+1)) (layer ha hu.le B n z t')) 0 = _
    unfold OldField.old
    rw [← speed_sum ha hu.le B n z t' i,← matrix_speed ha hu.le B (T_pos b) n z i ht']
    exact hM.symm
  have hv := (y i).F.unit t ht'
  constructor
  · have hx : PV.radius 0 ≤ width b first (lengths y) i t / 4 := by
      have hw' := hg.width hf hi ht'
      rw [show PV.radius 0 = 0 by simp [PV.radius,PV.sqLen]]
      linarith
    have hbound := hgev hl (hl.small hx) 1 le_rfl 1 one_pos
    rw [norm_iteratedFDeriv_one,hder] at hbound
    exact central_shear (zero_lt_one.trans_le hb) i (hK (i+1)) _ hv (by simpa using hbound)
  · have hδ := (y i).F.δ_pos (w_pos b i) ht'
    have hF : Continuous (younger ha hu.le B n z i t) :=
      younger_continuous ha hu.le B n i (z := fun _ : Point => z) (t := fun _ => t')
        (x := id) continuous_const continuous_const continuous_id
    have hν := younger_bound (B := B) ha hu.le hf hg hm he hi t'
    have ho := younger_even ha hu.le B n z i t'
    obtain ⟨hD,hd',hdr,_⟩ := hd i
    obtain ⟨h₁,h₂,h₃⟩ := hfits hf hg hs i hi t ht'
    change Admissible α D A d (D*q^1000) (outer ha hu B n i d z (y i) t')
    rw [outer_eq ha hu B n i d z (y i) t']
    exact had hl hD hd' hdr hδ hv hF.measurable hν ho h₁ h₂ h₃ hder

end GsqgSingular.BareTangent
