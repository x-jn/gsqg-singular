/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetMultiplier
public import GsqgSingular.RieszWeightedInverse

@[expose] public section

/-!
# Pointwise row decomposition on the closed strips
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Bump Scales density both scalarWave graphRow)
open Horizontal Horizontal.VerticalJet

variable {α L δ R ε k ζ t : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ} {n : ℤ}

def imageRow (α δ k : ℝ) (f : ℝ → ℂ) (t z : ℝ) :=
  localizedImage α δ k (t-z) * (sign z:ℂ) * f z

theorem imageRow_identity (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (hf : MemLp f 2 (both (density φ))) (k t : ℝ) :
    Integrable (imageRow α δ k f t) (both (density φ)) ∧
    (∫ z, imageRow α δ k f t z ∂both (density φ)) =
      imagePotential α δ k (scalarWave φ f) t := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hi := p.scalarWave_integrable s.thin hf
  have he : (fun z => (Band.evenBump φ z)^2 • imageRow α δ k f t z) =
      fun z => scalarWave φ f z * localizedImage α δ k (t-z) := by
    funext z
    rw [p.scalarWave_eq s.thin]
    simp only [imageRow,Complex.real_smul]
    ring
  rw [p.graph_integral s.thin,p.graph_integrable s.thin,he]
  exact ⟨(imagePotential_smooth ha hu hL hδ hper hi k).2 _,rfl⟩

theorem foldedRow_split (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (ht : t ∈ domain ε) (f : ℝ → ℂ) :
    foldedRow α L (δ*n) f t =ᵐ[both (density φ)]
      (graphRow (α-1) |δ*n| f t + imageRow α δ (δ*n) f t) := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  filter_upwards [p.profile.both_domain] with z hz
  have hv : |t-z| ≤ 3 := (abs_sub _ _).trans (by
    linarith [jet_domain_le s.thin ht,jet_domain_le s.thin hz])
  rw [Pi.add_apply,foldedRow,imageRow,localizedImage_eq ha hu hL hδ hper hn hv,
    replica,block,graphRow,Complex.ofReal_sub]
  ring

theorem foldedRow_decompose (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (ht : t ∈ domain ε) (hf : MemLp f 2 (both (density φ))) :
    (Integrable (foldedRow α L (δ*n) f t) (both (density φ)) ↔
      Integrable (graphRow (α-1) |δ*n| f t) (both (density φ))) ∧
    (Integrable (graphRow (α-1) |δ*n| f t) (both (density φ)) →
      (∫ z, foldedRow α L (δ*n) f t z ∂both (density φ)) =
      (∫ z, graphRow (α-1) |δ*n| f t z ∂both (density φ)) +
        imagePotential α δ (δ*n) (scalarWave φ f) t) := by
  have h := foldedRow_split s p hL hδ hper hn ht f
  obtain ⟨hi,he⟩ := imageRow_identity s p hL hδ hper hf (δ*n) t
  refine ⟨⟨fun hh => ?_,fun hh => (hh.add hi).congr h.symm⟩,fun hh => ?_⟩
  · simpa only [add_sub_cancel_right] using ((hh.congr h).sub hi)
  rw [integral_congr_ae h,integral_add' hh hi,he]

theorem foldedRow_continuous (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (hf : MemLp f 2 (both (density φ))) (hc : ContinuousOn f (domain ε)) :
    (∀ t ∈ domain ε, Integrable (foldedRow α L (δ*n) f t) (both (density φ))) ∧
      ContinuousOn (graphAction (density φ) α L (δ*n) f) (domain ε) := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hU := (shear_smooth ha hu (by linarith [two_le_pi] : 10 < L)
    hδ hper s.thin p).continuous
  obtain ⟨hi,hh⟩ := Band.graph_row_continuous s p hc |δ*n|
  have hi' := (imagePotential_smooth ha hu hL hδ hper
    (p.scalarWave_integrable s.thin hf) (δ*n)).1.continuous
  have h (z : ℝ) (hz : z ∈ domain ε) := foldedRow_decompose s p hL hδ hper hn hz hf
  have hr : ContinuousOn (fun t => ∫ z, foldedRow α L (δ*n) f t z ∂both (density φ))
      (domain ε) := (hh.add hi').continuousOn.congr (fun z hz => (h z hz).2 (hi z))
  exact ⟨fun z hz => (h z hz).1.mpr (hi z), continuousOn_const.mul
    ((((Complex.continuous_ofReal.comp hU).neg.continuousOn).mul hc).add hr)⟩

theorem GraphResolvent.pointwise (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (hf : MemLp f 2 (both (density φ))) (hc : ContinuousOn f (domain ε))
    (hg : ContinuousOn g (domain ε)) (h : GraphResolvent (density φ) α L (δ*n) ζ g f) :
    ∀ z ∈ domain ε, Integrable (foldedRow α L (δ*n) f z) (both (density φ)) ∧
      (ζ:ℂ)*f z - graphAction (density φ) α L (δ*n) f z = g z := by
  obtain ⟨hi,hh⟩ := foldedRow_continuous s p hL hδ hper hn hf hc
  have he := p.both_eq_of_ae s.pos (((continuousOn_const (c:=(ζ:ℂ))).mul hc).sub hh)
    hg (h.mono fun _ hz => hz.2)
  exact fun z hz => ⟨hi z hz,he hz⟩

end GsqgSingular.Riesz
