/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszWeak
public import GsqgSingular.RieszLinearSign

@[expose] public section

/-!
# Reflection of the periodic integral equations

The full graph is measured against the positive density on both
strips, with the sign included in the row. The proof follows the
pairing in BandRows, now with the actual periodic kernel.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Space Profile density kc Scales Bump both parity)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {R ε k a α δ L : ℝ}
  {x y : Space ν} {n : ℤ}

def foldedRow (α L k : ℝ) (f : ℝ → ℂ) (t z : ℝ) : ℂ :=
  (periodicBlock (α-1) L k (t-z):ℂ) * (sign z:ℂ) * f z

def foldedGraph (ν : Measure ℝ) (α L k a : ℝ) (f : ℝ → ℂ) : Prop :=
  MemLp f 2 (both ν) ∧ ¬ (f =ᵐ[both ν] 0) ∧
    ∀ᵐ t ∂both ν, Integrable (foldedRow α L k f t) (both ν) ∧
      (∫ z, foldedRow α L k f t z ∂both ν) = ((periodicU ν (α-1) L t:ℂ) - Complex.I*a) * f t

theorem periodicU_odd (ν : Measure ℝ) (q L y : ℝ) :
    periodicU ν q L (-y) = -periodicU ν q L y := by
  unfold periodicU periodFold
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => Band.U ν q (-y+(j:ℝ)*L)),← tsum_neg]
  exact tsum_congr fun j => by
    simp only [Equiv.neg_apply,Int.cast_neg,neg_mul,← neg_add,Band.U_odd]

theorem periodicBlock_abs (q L k y : ℝ) :
    periodicBlock q L k |y| = periodicBlock q L k y := by
  cases le_total 0 y with
  | inl h => rw [abs_of_nonneg h]
  | inr h => rw [abs_of_nonpos h,periodicBlock_even]

omit [IsProbabilityMeasure ν] in
theorem foldedRow_neg (α L k : ℝ) (x y : Space ν) (t z : ℝ) :
    foldedRow α L k (parity x y) (-t) (-z) = conj (foldedRow α L k (parity x y) t z) := by
  rw [foldedRow,foldedRow,show -t - -z = -(t-z) by ring,periodicBlock_even]
  simp [Band.parity_neg,Real.sign_neg]

omit [IsProbabilityMeasure ν] in
theorem foldedRow_pair (α L k : ℝ) (x y : Space ν) (t : ℝ) {z : ℝ} (hz : 0 < z) :
    foldedRow α L k (parity x y) t z + foldedRow α L k (parity x y) t (-z) =
      ((periodicPair α L k 2 (t,z) * x z:ℝ):ℂ) +
      Complex.I * ((periodicPair α L k 0 (t,z) * y z:ℝ):ℂ) := by
  simp only [foldedRow,Band.parity_neg,Band.parity_pos x y hz,Real.sign_neg,Real.sign_of_pos hz,
    sub_neg_eq_add,periodicPair,Band.a,Band.r,periodicBlock_abs,map_add,map_mul,
    Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

theorem foldedRow_reflected (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Profile ε ν)
    (x y : Space ν) {t : ℝ} (ht : t ∈ Band.I ε) :
    Integrable (fun z => foldedRow α L (δ*n) (parity x y) t (-z)) ν := by
  let k := δ*n
  have hi : MemLp (fun z => parity x y (-z)) 2 ν :=
    (MeasurableEquiv.neg ℝ).memLp_map_measure_iff.mp
      (memLp_add_measure.mp (Band.parity_memLp s p x y)).2
  have hm : Measurable (fun z : ℝ => -(periodicBlock (α-1) L k (t+z):ℂ)) := by
    have hh := periodicBlock_measurable s.exponent L k
    fun_prop
  have hb : ∀ᵐ z ∂ν, ‖-(periodicBlock (α-1) L k (t+z):ℂ)‖ ≤
      Band.d (α-1) + modeConstant α * (2*π)^(α-1) * L^(-(α-1)) := by
    filter_upwards [p.strip] with z hz
    have hr : 1 ≤ t+z := (s.geom (w:=(t,z)) ⟨ht,hz⟩).2.2.1
    have hr' := zero_lt_one.trans_le hr
    have he := replica_bound ha hu hL hδ hper hn
      (show |t+z| ≤ 4 by rw [abs_of_pos hr']; linarith [(s.point ht).2,(s.point hz).2])
    have hg := (Band.G_le_base s.exponent |k| hr').trans (Band.base_upper s.exponent hr)
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (periodicBlock_nonneg s.exponent _ _ _)]
    change |periodicBlock (α-1) L k (t+z)-block (α-1) k (t+z)| ≤ _ at he
    rw [block,abs_of_pos hr'] at he
    linarith only [hg,(abs_le.mp he).2]
  refine ((hi.integrable (by norm_num)).bdd_mul hm.aestronglyMeasurable hb).congr ?_
  filter_upwards [p.strip] with z hz
  have hz' : 0 < z := by linarith [(s.point hz).1]
  simp [foldedRow,Real.sign_neg,Real.sign_of_pos hz',k]

theorem foldedRow_integral (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Profile ε ν)
    {t : ℝ} (ht : t ∈ Band.I ε)
    (hx : Integrable (fun z => periodicPair α L (δ*n) 2 (t,z) * x z) ν)
    (hy : Integrable (fun z => periodicPair α L (δ*n) 0 (t,z) * y z) ν) :
    Integrable (foldedRow α L (δ*n) (parity x y) t) (both ν) ∧
      (∫ z, foldedRow α L (δ*n) (parity x y) t z ∂both ν) =
       (periodicT α L (δ*n) 2 x t:ℂ) + Complex.I * (periodicT α L (δ*n) 0 y t:ℂ) := by
  let k := δ*n
  let F := foldedRow α L k (parity x y) t
  have he : (fun z => F z + F (-z)) =ᵐ[ν]
      fun z => ((periodicPair α L k 2 (t,z) * x z:ℝ):ℂ) +
        Complex.I * ((periodicPair α L k 0 (t,z) * y z:ℝ):ℂ) := by
    filter_upwards [p.strip] with z hz
    exact foldedRow_pair α L k x y t (by linarith [(s.point hz).1])
  have h₁ : Integrable (fun z => ((periodicPair α L k 2 (t,z) * x z : ℝ):ℂ)) ν :=
    hx.ofReal (𝕜:=ℂ)
  have h₂ : Integrable (fun z => Complex.I*((periodicPair α L k 0 (t,z) * y z : ℝ):ℂ)) ν :=
    (hy.ofReal (𝕜:=ℂ)).const_mul Complex.I
  have hneg := foldedRow_reflected ha hu hL hδ hper hn s p x y ht
  have hpos : Integrable F ν := by
    refine (((h₁.add h₂).congr he.symm).sub hneg).congr (Eventually.of_forall fun z => ?_)
    exact add_sub_cancel_right (F z) (F (-z))
  have href : Integrable F (ν.map (MeasurableEquiv.neg ℝ)) :=
    (integrable_map_equiv _ _).mpr hneg
  refine ⟨hpos.add_measure href,?_⟩
  rw [both,integral_add_measure hpos href,integral_map_equiv]
  change (∫ z, F z ∂ν) + (∫ z, F (-z) ∂ν) = _
  rw [← integral_add hpos hneg,integral_congr_ae he]
  rw [integral_add h₁ h₂,
    integral_const_mul,integral_complex_ofReal,integral_complex_ofReal]
  rfl

theorem DirectPeriodic.graph (hd : DirectPeriodic α L (δ*n) a x y)
    (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Profile ε ν)
    (hx : x ≠ 0) : foldedGraph ν α L (δ*n) a (parity x y) := by
  refine ⟨Band.parity_memLp s p x y,Band.parity_ne_zero s p hx y,?_⟩
  let F := foldedRow α L (δ*n) (parity x y)
  have h : ∀ᵐ t ∂ν, Integrable (F t) (both ν) ∧
      (∫ z, F t z ∂both ν) = ((periodicU ν (α-1) L t:ℂ)-Complex.I*a) * parity x y t := by
    filter_upwards [p.strip,hd] with t ht hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
    obtain ⟨hi,he⟩ := foldedRow_integral ha hu hL hδ hper hn s p ht h₂ h₁
    refine ⟨hi,?_⟩
    dsimp only [F]
    rw [he,Band.parity_pos x y (by linarith [(s.point ht).1]),
      show periodicT α L (δ*n) 0 y t = periodicU ν (α-1) L t * y t - a*x t by linarith,
      show periodicT α L (δ*n) 2 x t = periodicU ν (α-1) L t * x t + a*y t by linarith]
    push_cast
    linear_combination (a:ℂ) * (y t:ℂ) * Complex.I_sq
  refine ae_add_measure_iff.mpr ⟨h,(MeasurableEquiv.neg ℝ).measurableEmbedding.ae_map_iff.mpr ?_⟩
  filter_upwards [h] with t ht
  change Integrable (F (-t)) (both ν) ∧ (∫ z, F (-t) z ∂both ν) =
    ((periodicU ν (α-1) L (-t):ℂ)-Complex.I*a) * parity x y (-t)
  constructor
  · rw [← Band.both_reflect ν,integrable_map_equiv,← memLp_one_iff_integrable]
    have hi := memLp_one_iff_integrable.mpr ht.1
    exact hi.star.ae_eq (Eventually.of_forall fun z => (foldedRow_neg _ _ _ x y t z).symm)
  have he : (∫ z, F (-t) z ∂both ν) = conj (∫ z, F t z ∂both ν) := by
    rw [← integral_conj,← Band.both_reflect ν,integral_map_equiv,Band.both_reflect ν]
    exact integral_congr_ae (Eventually.of_forall fun z => foldedRow_neg _ _ _ x y t z)
  rw [he,ht.2,periodicU_odd,Band.parity_neg]
  simp only [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  ring

end GsqgSingular.Riesz
