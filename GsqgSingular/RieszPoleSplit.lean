/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRingSpectrum

@[expose] public section

/-!
# Splitting the shifted range at an off-axis point

The graph correction has rank at most one, so the shifted range has
codimension at most one. Exclusion of a Jordan chain then gives a
complement equal to the eigenspace. This decomposition survives the
transfer to the scalar block even when the inclusion has nonclosed range.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Bump density)

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {J : E →ₗ[ℂ] F} {P : E →L[ℂ] E} {S T : F →L[ℂ] F} {z : ℂ} {b : F}

def SplitShift (S : F →L[ℂ] F) (z : ℂ) : Prop :=
  ∀ f, ∃ u v, spectralShift S z u = 0 ∧ f = u + spectralShift S z v

theorem rank_split (ht : Function.Bijective (spectralShift T z))
    (hd : ∀ x, ∃ c : ℂ, T x = S x + c • b)
    (hs : SimpleEigen S z) : SplitShift S z := by
  have solve (f : F) : ∃ v : F, ∃ c : ℂ, spectralShift S z v = f + c • b := by
    obtain ⟨v,rfl⟩ := ht.2 f
    obtain ⟨c,hc⟩ := hd v
    exact ⟨v,c,by rw [spectralShift_apply,spectralShift_apply,hc,← sub_sub,
      sub_add_cancel]⟩
  obtain ⟨x,hx,he,_⟩ := hs.1
  obtain ⟨u,d,hdu⟩ := solve x
  have hd' : d ≠ 0 := by
    intro h
    exact hx (hs.2 x u he (by rw [hdu,h,zero_smul,add_zero]))
  intro f
  obtain ⟨v,c,hcv⟩ := solve f
  refine ⟨(c/d) • x,v-(c/d) • u,by rw [map_smul,spectralShift_apply,he,sub_self,smul_zero],?_⟩
  rw [map_sub,map_smul,hdu,hcv,smul_add,smul_smul,div_mul_cancel₀ _ hd']
  abel

theorem Transfer.split (h : Transfer J P S z) (hs : SplitShift P z) : SplitShift S z := by
  intro f
  obtain ⟨g,y,hg⟩ := h.onto f
  obtain ⟨u,v,hu,rfl⟩ := hs y
  refine ⟨-J u,g-J v,by rw [map_neg,h.shift,hu,map_zero,neg_zero],?_⟩
  rw [map_sub,hg,h.shift,map_add]
  abel

theorem SplitShift.neg (h : SplitShift S (-z)) : SplitShift (-S) z := by
  intro f
  obtain ⟨u,v,hu,hv⟩ := h f
  have hh (x : F) : spectralShift (-S) z x = -spectralShift S (-z) x := by
    change z • x - (-S x) = -((-z) • x - S x)
    rw [neg_smul]
    abel
  exact ⟨u,-v,by rw [hh,hu,neg_zero],by rw [map_neg,hh,neg_neg,hv]⟩

end General

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α L k R ε g c : ℝ}
  {H : Operators ν α L k} {z : ℂ} {φ : ℝ → ℝ}

theorem Stabilized.split (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hz : z.re ≠ 0)
    (hs : SimpleEigen (H.complex s p) z) : SplitShift (H.complex s p) z := by
  let P := signedGenerator (op (H.repaired g)) (op H.K) k
  have h₁ := Hyperplane.block_symmetric (H.repaired_symm g) (op_symm H.K_symm)
  have hb := positive_shift h₁ (Hyperplane.pairRotation _) k hc h.positive z hz
  exact rank_split (complexGraph_bijective s p P z hb)
    (complexGraph_rank s p (H.rank_step g)) hs

theorem split_lattice (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, n ≠ 0 →
    ∀ S : RingSpace L →L[ℂ] RingSpace L, ScalarRepresentation φ α L (δ*n) S →
    ∀ z : ℂ, z.re ≠ 0 → z ∈ spectrum ℂ S → SimpleEigen S z ∧ SplitShift S z := by
  filter_upwards [stabilized_lattice ha hu s p,eventually_gt_atTop (10*π)] with L ht hL
  intro δ hδ hper
  obtain ⟨J,hj⟩ := inclusion_exists s.thin p L
  have hh (n : ℤ) (hn : n ≠ 0) (hk : 0 < δ*n) (S : RingSpace L →L[ℂ] RingSpace L)
      (hs : ScalarRepresentation φ α L (δ*n) S) (z : ℂ) (hz : z.re ≠ 0)
      (hsp : z ∈ spectrum ℂ S) : SimpleEigen S z ∧ SplitShift S z := by
    obtain ⟨H⟩ := operators_exist ha hu s p hL hδ hper hn
    obtain ⟨c,hc,ha'⟩ := ht δ hδ hper n hk H
    have hm := ScalarRepresentation.transfer ha hu s p hL hδ hper hk hj H hs hz
    have he := ha'.simple hc s p.profile hk hz (hm.spectrum_iff.mpr hsp)
    exact ⟨hm.simple he,hm.split (ha'.split hc s p.profile hz he)⟩
  intro n hn S hs z hz he
  rcases lt_or_gt_of_ne (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr hn)) with hk|hk
  · have h₁ : 0 < δ*((-n:ℤ):ℝ) := by rw [Int.cast_neg,mul_neg]; exact neg_pos.mpr hk
    have h₂ : ScalarRepresentation φ α L (δ*((-n:ℤ):ℝ)) (-S) := by
      rw [Int.cast_neg,mul_neg]
      exact hs.neg
    have h₃ := hh (-n) (neg_ne_zero.mpr hn) h₁ (-S) h₂ (-z) (by simpa using hz)
      (neg_spectrum_iff.mpr (by simpa using he))
    simpa only [neg_neg] using And.intro h₃.1.neg h₃.2.neg
  exact hh n hn hk S hs z hz he

end GsqgSingular.Riesz
