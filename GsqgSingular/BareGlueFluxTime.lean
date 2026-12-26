/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueFlux
public import GsqgSingular.BareGlueClock
public import GsqgSingular.EarlyEnergyTime

@[expose] public section

/-!
# Time evolution of the localized square integral
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy EarlyKernel
open GlobalEnergy (axis step jet)
open PV.Convolution (component)
open FourierDeriv (divergence)
attribute [local instance] EarlyEnergy.planeHaar

variable {α d ν A B H h χ : ℝ} {f g p φ ψ π₀ : Field} {U : Point → Point}

open EarlyProfile (CompactSlab)
variable {T t : ℝ} {u v Φ Ψ : Path}

theorem compact_area (hu : Joint T u) (hv : Joint T v) (ht : CompactSlab T u)
    (he : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => u r x) (v s x) s) :
    ContinuousOn (fun s => area (u s)) (Icc 0 T) ∧
    ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => area (u r)) (2 * pair (u s) (v s)) s := by
  obtain ⟨K,hK,h⟩ := ht
  let H := fun (s : ℝ) (x : Point) => (u s x)^2
  let D := fun (s : ℝ) (x : Point) => 2*(u s x*v s x)
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ K) :=
    (hu.pow 2).mono (prod_mono_right (subset_univ _))
  have hd : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ K) :=
    (continuousOn_const.mul (hu.mul hv)).mono (prod_mono_right (subset_univ _))
  have hz {s x} (hs : s ∈ Icc 0 T) (hx : x ∉ K) : u s x = 0 :=
    Classical.byContradiction fun hg => hx (h _ hs hg)
  have hr (s : ℝ) (hs : s ∈ Icc 0 T) : area (u s) = ∫ x in K, H s x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := H s) fun x hx => by simp [H,hz hs hx]).symm
  refine ⟨(compact_continuous hK hc).congr (fun s hs => hr s hs),fun s hs => ?_⟩
  have hdt := compact_deriv hK hc hd (fun t ht x _ => by
    refine ((he t ht x).pow 2).congr_deriv ?_
    simp only [D,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring) hs

  refine (hdt.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    exact hr t ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := D s)
    (fun x hx => by simp [D,hz (Ioo_subset_Icc_self hs) hx]),integral_const_mul]
  rfl

theorem weighted_area (hu : Track T 0 u v) (hΦ : Joint T Φ) (hRate : Joint T Ψ)
    (ht : CompactSlab T Φ)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => Φ r x) (Ψ t x) t) :
    ContinuousOn (fun s => area (Φ s * u s)) (Icc 0 T) ∧
    ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => area (Φ r * u r))
      (2 * pair (Φ s * u s) (weightedRate (Φ s) (Ψ s) (u s) (v s))) s := by
  have h₁ : Joint T u := joint_jet hu.1 (w := []) (by decide)
  have h₂ : Joint T v := joint_jet hu.2.1 (w := []) le_rfl
  have h₃ : CompactSlab T (Φ*u) := by
    obtain ⟨K,hK,h⟩ := ht
    refine ⟨K,hK,fun s hs x hx => h _ hs (show Φ s x ≠ 0 from ?_)⟩
    intro h₀
    exact hx (show Φ s x*u s x = 0 by rw [h₀,zero_mul])

  apply compact_area (u := Φ*u) (v := fun s => weightedRate (Φ s) (Ψ s) (u s) (v s))
    (hΦ.mul h₁) ((hRate.mul h₁).add (hΦ.mul h₂)) h₃
  intro s hs x
  exact (he s hs x).mul
    ((hu.2.2 s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2))

end GsqgSingular.BareGlue
