/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszShiftScale
public import GsqgSingular.RieszReplicaGraph

@[expose] public section

/-!
# The realified periodic Hamiltonian on the weighted complex graph

We use the parity isometry of HyperplaneEquiv for both quadratures.
The action is identified almost everywhere with the periodic row.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density both parity)
open Hyperplane (Pair Graph FullGraph graphEquiv pairGraph_ae ShiftBound)

variable {ν : Measure ℝ}
  {α R ε k L δ c ζ : ℝ} {n : ℤ} {φ : ℝ → ℝ}

def graphAction (ν : Measure ℝ) (α L k : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  Complex.I * (k:ℂ) * (-(periodicU ν (α-1) L t:ℂ) * f t +
    ∫ z, foldedRow α L k f t z ∂both ν)

theorem graph_reflect (α L k : ℝ) (x y : Space ν) (t : ℝ)
    (h : Integrable (foldedRow α L k (parity x y) t) (both ν)) :
    Integrable (foldedRow α L k (parity x y) (-t)) (both ν) ∧
      graphAction ν α L k (parity x y) (-t) = -conj (graphAction ν α L k (parity x y) t) := by
  let F := foldedRow α L k (parity x y)
  constructor
  · rw [← Band.both_reflect ν,integrable_map_equiv,← memLp_one_iff_integrable]
    exact (memLp_one_iff_integrable.mpr h).star.ae_eq
      (Eventually.of_forall fun z => (foldedRow_neg _ _ _ x y t z).symm)
  have he : (∫ z, F (-t) z ∂both ν) = conj (∫ z, F t z ∂both ν) := by
    rw [← integral_conj,← Band.both_reflect ν,integral_map_equiv,Band.both_reflect ν]
    exact integral_congr_ae (Eventually.of_forall fun z => foldedRow_neg _ _ _ x y t z)
  unfold F at he
  rw [graphAction,graphAction,he,periodicU_odd,Band.parity_neg]
  simp only [map_mul,map_add,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  ring

theorem graph_add_I {u v f : ℝ → ℂ}
    (he : ∀ᵐ z ∂both ν, f z = u z + Complex.I * v z) {t : ℝ}
    (ht : f t = u t + Complex.I * v t)
    (hu : Integrable (foldedRow α L k u t) (both ν))
    (hv : Integrable (foldedRow α L k v t) (both ν)) :
    Integrable (foldedRow α L k f t) (both ν) ∧
      graphAction ν α L k f t = graphAction ν α L k u t +
        Complex.I * graphAction ν α L k v t := by
  have hr : foldedRow α L k f t =ᵐ[both ν]
      fun z => foldedRow α L k u t z + Complex.I * foldedRow α L k v t z := by
    filter_upwards [he] with z hz
    rw [foldedRow,foldedRow,foldedRow,hz]
    ring
  refine ⟨(hu.add (hv.const_mul Complex.I)).congr hr.symm,?_⟩
  rw [graphAction,graphAction,graphAction,integral_congr_ae hr,
    integral_add hu (hv.const_mul Complex.I),integral_const_mul,ht]
  ring

variable [IsProbabilityMeasure ν]

theorem Operators.parity_action (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (H : Operators (density φ) α L (δ*n)) (X : Graph (density φ)) :
    let u := parity X.fst X.snd
    let v := parity (H.generator X).fst (H.generator X).snd
    ∀ᵐ t ∂both (density φ), Integrable (foldedRow α L (δ*n) u t) (both (density φ)) ∧
      graphAction (density φ) α L (δ*n) u t = v t := by
  intro u v
  let k := δ*n
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  have hx := periodic_row (x:=X.fst) (y:=op H.A X.fst) (a:=1)
    (image_small ha hu hL hδ hper hn s p (by norm_num : |(2:ℝ)-1| ≤ 1)) s p.profile hk
    (fun z => by rw [one_mul,op_inner,H.A_eq,periodicForm])
  have hy := periodic_row (x:=X.snd) (y:=op H.K X.snd) (a:=1)
    (image_small ha hu hL hδ hper hn s p (by norm_num : |(0:ℝ)-1| ≤ 1)) s p.profile hk
    (fun z => by rw [one_mul,op_inner,H.K_eq,periodicForm])
  have hp : ∀ᵐ t ∂density φ, Integrable (foldedRow α L k u t) (both (density φ)) ∧
      graphAction (density φ) α L k u t = v t := by
    filter_upwards [p.profile.strip,hx,hy,Lp.coeFn_smul k (op H.K X.snd),
      Lp.coeFn_smul k (-op H.A X.fst),Lp.coeFn_neg (op H.A X.fst)]
      with t ht h₁ h₂ hs hw hd
    obtain ⟨hi,he⟩ := foldedRow_integral ha hu hL hδ hper hn s p.profile ht h₁.1 h₂.1
    have ht' : 0 < t := by linarith [(s.point ht).1]
    refine ⟨hi,?_⟩
    change graphAction _ α L (δ*n) (parity X.fst X.snd) t =
      parity (k • op H.K X.snd) (k • (-op H.A X.fst)) t
    have hD := (h₁.2.trans (one_mul _)).symm
    have hK := (h₂.2.trans (one_mul _)).symm
    rw [graphAction,he,Band.parity_pos X.fst X.snd ht',Band.parity_pos _ _ ht',
      hs,hw,Pi.smul_apply,Pi.smul_apply,hd,Pi.neg_apply,hD,hK]
    apply Complex.ext <;> simp [k] <;> ring_nf
    simp
  refine ae_add_measure_iff.mpr ⟨hp,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [hp] with t ht
  obtain ⟨hi,he⟩ := graph_reflect α L k X.fst X.snd t ht.1
  refine ⟨hi,he.trans ?_⟩
  unfold u at ht
  rw [ht.2]
  exact (Band.parity_neg _ _ _).symm

def Operators.full (H : Operators ν α L k) (s : Scales (α-1) R ε) (p : Profile ε ν) :
    FullGraph ν →L[ℝ] FullGraph ν :=
  let e := graphEquiv s p
  e.toContinuousLinearMap.comp ((Hyperplane.block H.generator H.generator).comp
    e.symm.toContinuousLinearMap)

theorem Operators.full_apply (H : Operators ν α L k) (s : Scales (α-1) R ε)
    (p : Profile ε ν) (X : Pair (Graph ν)) :
    H.full s p (graphEquiv s p X) =
      graphEquiv s p (Hyperplane.block H.generator H.generator X) := by
  change graphEquiv s p (Hyperplane.block _ _ ((graphEquiv s p).symm (graphEquiv s p X))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem Operators.full_bound (H : Operators ν α L k) (s : Scales (α-1) R ε)
    (p : Profile ε ν) (h : ShiftBound H.generator ζ c) (hc : 0 ≤ c) :
    ShiftBound (H.full s p) ζ c :=
  (h.doubled hc).transport (graphEquiv s p) (by positivity : 0 < Real.sqrt 2)
    (Hyperplane.graphEquiv_norm s p) _ (H.full_apply s p)

theorem Operators.full_ae (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (H : Operators (density φ) α L (δ*n)) (f : FullGraph (density φ)) :
    ∀ᵐ z ∂both (density φ), Integrable (foldedRow α L (δ*n) f z) (both (density φ)) ∧
      (H.full s p.profile f) z = graphAction (density φ) α L (δ*n) f z := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p.profile).surjective f
  rw [H.full_apply]
  filter_upwards [pairGraph_ae s p.profile X,
    pairGraph_ae s p.profile (Hyperplane.block H.generator H.generator X),
    H.parity_action ha hu s p hL hδ hper hk X.fst,
    H.parity_action ha hu s p hL hδ hper hk X.snd] with z he hf hx hy
  obtain ⟨hi,h⟩ := graph_add_I (pairGraph_ae s p.profile X) he hx.1 hy.1
  rw [hx.2,hy.2] at h
  exact ⟨hi,hf.trans h.symm⟩

end GsqgSingular.Riesz
