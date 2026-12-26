/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszReplicaSmooth
public import GsqgSingular.BandSmoothPointwise

@[expose] public section

/-!
# A smooth representative of the actual periodic graph mode

The singular line term is regularized by Fourier gain. The other
images contribute only a smooth source. Nothing is assumed about
the pointwise values of the initial L² representatives.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density both scalarWave evenBump)

variable {α δ L k a ε R : ℝ} {φ : ℝ → ℝ} {n : ℤ} {f g G : ℝ → ℂ}

theorem scalarWave_eq (p : Bump ε φ) (f : ℝ → ℂ) :
    scalarWave φ f = graphProduct φ f := by
  funext z
  simp only [scalarWave,graphProduct,← derivative_eq_signed p,Complex.real_smul]

theorem foldedRow_scalar (he : ε ≤ 1/10) (p : Bump ε φ)
    (α L k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    (∫ z, foldedRow α L k f t z ∂both (density φ)) =
      rowIntegral α L k (scalarWave φ f) t := by
  rw [p.graph_integral he]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [p.scalarWave_eq he]
  simp only [foldedRow,Complex.real_smul]
  ring

theorem foldedGraph.row (H : foldedGraph (density φ) α L k a f)
    (he : ε ≤ 1/10) (p : Bump ε φ) :
    ∀ᵐ t, evenBump φ t ≠ 0 →
      rowIntegral α L k (scalarWave φ f) t = divider φ α L a t * f t := by
  filter_upwards [(p.graph_ae he).mp H.2.2] with t ht hu
  exact (foldedRow_scalar he p α L k f t).symm.trans (ht hu).2

theorem foldedGraph.forcing (H : foldedGraph (density φ) α L (δ*n) a f)
    (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hk : 0 < δ*n) (hp : 0 < a)
    (s : Scales (α-1) R ε) (p : Bump ε φ) :
    let g := scalarWave φ f
    g =ᵐ[volume] fun t => feedback φ α L a t * Band.potential (α-1) (δ*n) g t +
      feedback φ α L a t * imagePotential α δ (δ*n) g t := by
  intro g
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  have hi : Integrable g := p.scalarWave_integrable s.thin H.1
  have hs : ∀ z, 5/4 ≤ |z| → g z = 0 := by
    rw [show g = graphProduct φ f from scalarWave_eq p _]
    exact graphProduct_zero s.thin p f
  filter_upwards [H.row s.thin p,(Band.potential_integrable s.exponent hk hi).2]
    with t ht hw
  have h₀ : g t = (GraphLevel.signedDensity φ t:ℂ) * f t :=
    congrFun (scalarWave_eq p f) t
  rw [h₀,← mul_add,feedback]
  by_cases h : evenBump φ t = 0
  · simp only [GraphLevel.signedDensity_eq p s.thin,h,zero_pow (by decide : 2 ≠ 0),
      mul_zero,Complex.ofReal_zero,zero_mul]
  have ht' : |t| ≤ 5/4 := by
    linarith [(abs_lt.mp ((p.even_active s.thin t).mp h)).2,s.thin]
  rw [← rowIntegral_split ha hu hL hδ hper hn hi hs ht' hw]
  have ht'' : rowIntegral α L (δ*n) g t = divider φ α L a t * f t := ht h
  rw [ht'',mul_assoc,inv_mul_cancel_left₀ (divider_ne hp _ _ _ _)]

theorem foldedGraph.smooth_scalar (H : foldedGraph (density φ) α L (δ*n) a f)
    (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hk : 0 < δ*n) (hp : 0 < a)
    (s : Scales (α-1) R ε) (p : Bump ε φ) :
    ∃ g : ℝ → ℂ, scalarWave φ f =ᵐ[volume] g ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g := by
  have hi := p.scalarWave_integrable s.thin H.1
  obtain ⟨hc,hm⟩ := feedback_smooth ha hu (by linarith [two_le_pi]) hδ hper s.thin p hp
  have hv := (imagePotential_smooth ha hu hL hδ hper hi (δ*n)).1
  obtain ⟨g,hg,hd⟩ := forced_smoothing s.exponent hk hc hm (hc.mul hv) hm.mul_right hi
    (H.forcing ha hu hL hδ hper hk hp s p)
  refine ⟨g,hg,hd,HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc (-(5/4:ℝ)) (5/4)) from isCompact_Icc) ?_⟩
  let A := {t : ℝ | 5/4 < |t|}
  have ho : IsOpen A := isOpen_lt continuous_const continuous_abs
  have he : g =ᵐ[volume.restrict A] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem ho.measurableSet] with z hz hw
    rw [← hz,scalarWave_eq p]
    exact graphProduct_zero s.thin p f z (le_of_lt hw)
  have h₀ := Measure.eqOn_open_of_ae_eq he ho hd.continuous.continuousOn continuousOn_const
  intro t ht
  exact abs_le.mp (le_of_not_gt (fun h => ht (h₀ h)))

theorem rowIntegral_congr (hg : g =ᵐ[volume] G) (α L k t : ℝ) :
    rowIntegral α L k g t = rowIntegral α L k G t :=
  integral_congr_ae (hg.mono fun _ h => congrArg (· * _) h)

theorem foldedGraph.smooth_graph (H : foldedGraph (density φ) α L (δ*n) a f)
    (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hk : 0 < δ*n) (hp : 0 < a)
    (s : Scales (α-1) R ε) (p : Bump ε φ) :
    ∃ e : ℝ → ℂ, e =ᵐ[both (density φ)] f ∧ ContDiff ℝ ∞ e := by
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨g,hg,hd,hc⟩ := H.smooth_scalar ha hu hL hδ hper hk hp s p
  have hi : Integrable g := hd.continuous.integrable_of_hasCompactSupport hc
  have hi' := p.scalarWave_integrable s.thin H.1
  have hs : ∀ z, 5/4 ≤ |z| → scalarWave φ f z = 0 := by
    rw [scalarWave_eq p]
    exact graphProduct_zero s.thin p f
  have hb : LocallyIntegrable (fun v : ℝ => (block (α-1) (δ*n) v:ℂ)) :=
    (block_integrable s.exponent hk.ne').ofReal.locallyIntegrable
  have hv : ContDiff ℝ ∞ (Band.potential (α-1) (δ*n) g) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hd hb
  have hu' := (imagePotential_smooth ha hu hL hδ hper hi (δ*n)).1
  have ht := inverse_smooth ha hu (by linarith [two_le_pi]) hδ hper s.thin p hp
  refine ⟨_,?_,ht.mul (hv.add hu')⟩
  apply (p.graph_ae s.thin).mpr
  filter_upwards [H.row s.thin p,(Band.potential_integrable s.exponent hk hi').2] with t he hw h
  have ht' : |t| ≤ 5/4 := by
    linarith [(abs_lt.mp ((p.even_active s.thin t).mp h)).2,s.thin]
  have he₁ : Band.potential (α-1) (δ*n) g t = Band.potential (α-1) (δ*n) (scalarWave φ f) t :=
    integral_congr_ae (hg.symm.mono fun _ hz => congrArg (· * _) hz)
  have he₂ : imagePotential α δ (δ*n) g t = imagePotential α δ (δ*n) (scalarWave φ f) t :=
    integral_congr_ae (hg.symm.mono fun _ hz => congrArg (· * _) hz)
  rw [he₁,he₂,← rowIntegral_split ha hu hL hδ hper hn hi' hs ht' hw,he h,
    inv_mul_cancel_left₀ (divider_ne hp _ _ _ _)]

end GsqgSingular.Riesz
