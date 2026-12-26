/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileValues
public import GsqgSingular.EarlyProfileRange

@[expose] public section

/-!
# One parameter-dependent solution at all available orders

This establishes the characteristic and continuity part of ep:tail on
the original moving intervals. The same assignment can be used at
every higher regularity threshold. No energy smallness or decay of
the terminal perturbation is needed here.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open MovingFrame (Mat Frame)
open TimeChange (longitudinal transverse speed freq)
open FirstStretch (Box)
open StripTimes (exponent)
open GlobalEnergy (SupBound)
open PV.Convolution (component)
open EarlyKernel (kc εc)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {T P c C τ l L Q α f d M R : ℝ} {N : X → ℝ → Mat} {F : ∀ x, Frame T (N x)}
  {S : X → ℝ} {b : X → ℝ → ℝ} {O Y : X → Velocity} {Wb : X → Path} {g : X → Field}
  {K J A G : ℝ≥0}

theorem family_transport (ha : 1 < α) (hb : α < 2)
    (hD : ∀ p, TimeChange.Data T P c C τ l L Q (F p) (b p))
    (hf : 0 < f) (hQ : 1 ≤ Q) (hcost : f*l^2 ≤ Q)
    (hS : ∀ p, S p ∈ Icc 0 T)
    (hjoin : ∀ p, TimeChange.freq f T (F p).g (S p) = Q ^ StripTimes.exponent α) (hC : 4*C ≤ Q)
    (hN : Continuous (fun z : X × Icc 0 T => N z.1 z.2))
    (hB : ∀ p r, r ∈ Icc 0 T → Box (N p r) (C*P))
    (hT : 0 ≤ T) (hc : Continuous S)
    (hR : 1 ≤ R) (hd : 0 < d) (M : ℝ)
    (ho : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      O z.1.1 (S z.1.1 * z.1.2) z.2))
    (hy : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      Y z.1.1 (S z.1.1 * z.1.2) z.2))
    (hw : Continuous (fun z : (X × Icc (0:ℝ) 1) × Point =>
      Wb z.1.1 (S z.1.1 * z.1.2) z.2))
    (hg : Continuous (fun z : X × Point => g z.1 z.2))
    (ho₁ : ∀ p, Spatial (S p) 1 (O p))
    (hK : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ i,
      SupBound 1 1 (fun x => component i (O p r x)) K)
    (hy₁ : ∀ p, Spatial (S p) 1 (Y p))
    (hJ : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ i,
      SupBound 1 1 (fun x => component i (Y p r x)) J)
    (ho' : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ x, O p r (-x) = -O p r x)
    (hy' : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ x, Y p r (-x) = -Y p r x)
    (hY : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ x, 2*R < |x.1| → Y p r x = 0)
    (hw' : ∀ p, Spatial (S p) 2 (Wb p))
    (hwT : ∀ p, Transport (S p) (affine (longitudinal (F p)) (transverse (F p)) +
      background α d (speed α (Q*P) T (F p).g) (Wb p) (O p)) (Wb p))
    (hA : ∀ p, ∀ r ∈ Icc 0 (S p), SupBound 1 2 (Wb p r) A)
    (hw₀ : ∀ p x, Wb p 0 x ∈ Icc 0 1)
    (hw₁ : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ x, Wb p r (-x) = Wb p r x)
    (hw₂ : ∀ p, ∀ r ∈ Icc 0 (S p), ∀ x, 114/100 ≤ |x.2| → Wb p r x = 0)
    (hg' : ∀ p, ContDiff ℝ 1 (g p)) (hG : ∀ p, SupBound 1 1 (g p) G)
    (hg₀ : ∀ p x, g p x ∈ Icc 0 1) (hg₁ : ∀ p x, g p (-x) = g p x)
    (hg₂ : ∀ p x, 114/100 ≤ |x.2| → g p x = 0)
    (hcenter : ∀ p, g p 0 = 1)
    (hgS : ∀ p x, 2*R < |x.1| → g p x = Wb p (S p) x) :
    ∃ W : X → Path, LocallyUniform S W ∧ ∀ p,
      let ν := speed α (Q*P) T (F p).g
      let v := movingDrift α d M R (Q*P) (F p) (Wb p) (O p) (Y p) (W p)
      let u := W p - Wb p
      let V := forcing (Y p) ν (cutoff R) (kc α d (εc α M)) u
      Admissible (S p) (Wb p) ∧ Admissible (S p) (W p) ∧ W p (S p) = g p ∧
      (∀ t ∈ Icc 0 (S p), Set.range (W p t) = Icc 0 1 ∧
        ∀ x, W p t (-x) = W p t x) ∧
      (∃ k, Drift (S p) k v) ∧ Spatial (S p) 1 (W p) ∧ Transport (S p) v (W p) ∧
      Difference (S p) v V (Wb p) u ∧ CompactSlab (S p) u ∧
      ∀ m : ℕ, Spatial (S p) (m+1) (O p) → Spatial (S p) (m+1) (Y p) →
        Spatial (S p) (m+1+1) (Wb p) → ContDiff ℝ (m+1 : ℕ) (g p) →
        Spatial (S p) (m+1) v ∧ Spatial (S p) (m+1) (W p) ∧
        Spatial (S p) m (rightHandSide v (W p)) ∧
        Spatial (S p) (m+1) u ∧ Spatial (S p) (m+1) V ∧
        Spatial (S p) m (source v V (Wb p) u) := by
  have hs (p : X) := frame_transport (m := 0) ha hb (hD p) hf hQ hcost
    (hS p) (hjoin p) hC (FrameExistence.matrix_slice hN p) (hB p) hR hd M
    (ho₁ p) (hK p) (hy₁ p) (hJ p) (ho' p) (hy' p) (hY p)
    (hw' p) (hwT p) (hA p) (hw₀ p) (hw₁ p) (hw₂ p) (hg' p) (hG p)
    (hg₀ p) (hg₁ p) (hg₂ p) (hgS p)
  let W (p : X) := (hs p).2.choose
  have he (p : X) := (hs p).2.choose_spec
  refine ⟨W,?_,?_⟩
  · exact locallyUniform_of_continuous (moving_values (F := F) (m := 0) (n := 1)
      ha hb hd hN hT hc hS ho hy hw hw' (NNReal.coe_nonneg A) hA hg
      (fun p => (hs p).1) (fun p => (he p).1) (fun p => (he p).2.2.2.2.2.1)
      (fun p => (he p).2.2.2.2.2.2.1) (fun p => (he p).2.1))
  intro p
  obtain ⟨had,ht,heven,⟨k,hv⟩,_,hreg,htr,_,hdiff,_,_,hcomp⟩ := he p
  refine ⟨(hs p).1.background,had,ht,?_,⟨k,hv⟩,hreg,htr,hdiff,hcomp,?_⟩
  · intro r hr
    refine ⟨htr.range_Icc hreg hv had hr ?_ ?_,heven r hr⟩
    · rw [ht]
      exact ⟨(0,2),hg₂ p _ (by norm_num)⟩
    · rw [ht]
      exact ⟨0,hcenter p⟩
  intro m ho' hy' hw'' hg''
  have hn := FrameExistence.matrix_slice hN p
  exact early_upgrade ha hb hd (hs p).1 had hreg htr ht
    (strain_continuous _ (hS p).2 hn) (shear_continuous _ (hS p).2 hn) ho' hy' hw'' hg''

end GsqgSingular.EarlyProfile
