/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSlices
public import GsqgSingular.StretchClock

@[expose] public section

/-!
# Joining scalar profiles at the physical change of clock

Joint continuity only uses continuity of the frequency. It follows by evaluating
the unit frequency profile on a time-dependent dilation. In particular there is
no differentiation of the measured shear or its Lipschitz approximation.
-/

noncomputable section
open Set
namespace GsqgSingular.OldField
open GraphLevel TimeChange

variable {e a T S H Q α C l κ : ℝ} {φ p lam s g b b₀ ν : ℝ → ℝ}
    {Z : Event → ℝ} {W₀ : Path} {I : Set ℝ}

def branch (p lam : ℝ → ℝ) (Z : Event → ℝ) (s : ℝ → ℝ) : Path :=
  fun t => slice (GraphLevel.W p lam Z) (s t)

/-- A scalar profile in original time. The equality at the joining time is
part of the trace requirement below. -/
def splice (a : ℝ) (W₀ : Path) (p lam : ℝ → ℝ) (Z : Event → ℝ) (s : ℝ → ℝ) : Path :=
  fun t => if t ≤ a then W₀ t else branch p lam Z s t

theorem splice_left (p lam : ℝ → ℝ) (Z : Event → ℝ) (s : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ a) :
    splice a W₀ p lam Z s t = W₀ t := ite_eq_left ht

theorem splice_right (h : W₀ a = branch p lam Z s a) {t : ℝ} (ht : a ≤ t) :
    splice a W₀ p lam Z s t = branch p lam Z s t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact (splice_left p lam Z s le_rfl).trans h
  exact ite_eq_right (not_le.mpr ht)

theorem moving_continuous {X : Type*} [TopologicalSpace X] {U : Set X}
    (h : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContinuousOn lam I) {v : X → ℝ} (hv : ContinuousOn v U)
    (hm : MapsTo v U I) {z : X → Point} (hz : ContinuousOn z U) :
    ContinuousOn (fun x => slice (GraphLevel.W p lam Z) (v x) (z x)) U := by
  have hc := (h.W_C1 (lam := fun _ => 1) hi contDiffOn_const).continuousOn
  have he : ContinuousOn
      (fun x => ((v x,lam (v x)*(z x).1),(z x).2)) U :=
    (hv.prodMk ((hl.comp hv hm).mul hz.fst)).prodMk hz.snd
  refine (hc.comp he (fun x hx => ⟨⟨hm hx,trivial⟩,trivial⟩)).congr ?_
  intro x _
  change slice _ _ _ = slice (GraphLevel.W p (fun _ => 1) Z) (v x)
    (lam (v x)*(z x).1,(z x).2)
  simp only [graph_eq,displaced,one_mul]

theorem splice_admissible (hp : Band.Bump e φ) (ha : 0 ≤ a)
    (hW : EarlyProfile.Admissible a W₀) (h : Admissible e I (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContinuousOn lam I)
    (hs : ContinuousOn s (Icc a T)) (hM : MapsTo s (Icc a T) I)
    (ht : W₀ a = branch (signedDensity φ) lam Z s a) :
    EarlyProfile.Admissible T (splice a W₀ (signedDensity φ) lam Z s) := by
  constructor
  · let A := Icc 0 T × Point
    let u : A → ℝ := fun z => z.1.val
    let v : A → ℝ := fun z => splice a W₀ (signedDensity φ) lam Z s (u z) z.2
    let L := {z : A | u z ≤ a}
    let R := {z : A | a ≤ u z}
    have hu : Continuous u := continuous_subtypeVal.comp continuous_fst
    have he : ContinuousOn v L := by
      have hc : Continuous fun z : A => (projIcc 0 a ha (u z),z.2) :=
        (continuous_projIcc.comp hu).prodMk continuous_snd
      refine (hW.continuous.comp hc).continuousOn.congr ?_
      intro z hz
      have hz' : u z ∈ Icc 0 a := ⟨z.1.property.1,hz⟩
      change splice _ _ _ _ _ _ (u z) z.2 = W₀ (projIcc 0 a ha (u z)) z.2
      rw [splice_left _ _ _ _ hz'.2,projIcc_of_mem ha hz']
    have hf : ContinuousOn v R := by
      have hsub : MapsTo u R (Icc a T) := fun z hz => ⟨hz,z.1.property.2⟩
      refine (moving_continuous h hi hl (hs.comp hu.continuousOn hsub) (hM.comp hsub)
        (continuous_snd : Continuous (fun z : A => z.2)).continuousOn).congr ?_
      intro z hz
      exact congrFun (splice_right ht (show a ≤ u z from hz)) z.2
    have hcov : L ∪ R = univ := eq_univ_of_forall (fun z => le_total (u z) a)
    have hc := he.union_of_isClosed hf (isClosed_le hu continuous_const)
      (isClosed_le continuous_const hu)
    rw [hcov] at hc
    exact continuousOn_univ.mp hc
  intro t ht' z
  rcases le_total t a with he|he
  · rw [splice_left _ _ _ _ he]
    exact hW.range t ⟨ht'.1,he⟩ z
  rw [splice_right ht he]
  exact (slice_input hp h hi (hM ⟨he,ht'.2⟩) lam).2 z

theorem late_splice (hp : Band.Bump e φ) (ha : 0 ≤ a) (hS : 0 ≤ S)
    (hW : EarlyProfile.Admissible a W₀)
    (hL : Late a T α C l Q S κ g b b₀ ν)
    (h : Admissible e (span a T ν) (signedDensity φ) Z)
    (ht : W₀ a = branch (signedDensity φ) (TimeChange.freq κ T g ∘ physical a T ν) Z (clock T ν) a) :
    EarlyProfile.Admissible T
      (splice a W₀ (signedDensity φ) (TimeChange.freq κ T g ∘ physical a T ν) Z (clock T ν)) := by
  have hi : UniqueDiffOn ℝ (span a T ν) :=
    uniqueDiffOn_Icc (by linarith only [hL.coefficients.start,hS])
  obtain ⟨_,_,hl,_⟩ := hL.coefficients.lip
  refine splice_admissible hp ha hW h hi hl.continuousOn
    (fun t ht' => (hL.rescale.derivative t ht').continuousWithinAt) ?_ ht
  intro t ht'
  rw [← hL.rescale.onto]
  exact ⟨t,ht',rfl⟩

end GsqgSingular.OldField
end
