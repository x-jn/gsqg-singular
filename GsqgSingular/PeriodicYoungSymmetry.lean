/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungMode

@[expose] public section

/-!
# Reality and central reflection of the exterior modes

The lattice is reflected as a whole, including the anchored constants.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ComplexConjugate
namespace GsqgSingular.Riesz

theorem complexGreen_neg (α : ℝ) (x y : ℂ) :
    complexGreen α (-x) (-y) = complexGreen α x y := by
  have h (j : Mode) (x y : ℂ) : cPlane α (-j) (-x) (-y) = cPlane α j x y := by
    simp only [cPlane,cSquare,lattice,Prod.fst_neg,Prod.snd_neg]
    push_cast
    ring_nf
  rw [complexGreen,complexGreen,← (Equiv.neg Mode).tsum_eq (fun j => cImage α j (-x) (-y))]
  congr 1
  refine tsum_congr fun j => ?_
  have hz : cPlane α (-j) 0 0 = cPlane α j 0 0 := by simpa using h j 0 0
  simp only [Equiv.neg_apply,cImage,h,hz]

theorem complexGreen_conj {δ : ℝ} {x y : ℂ} (α : ℝ) (hδ : 0 < δ)
    (ht : Tube δ x y) :
    complexGreen α (conj x) (conj y) = conj (complexGreen α x y) := by
  rw [complexGreen,complexGreen,map_add,Complex.conj_ofReal,Complex.conj_tsum]
  congr 1
  refine tsum_congr fun j => ?_
  have hz : conj (cPlane α j 0 0) = cPlane α j 0 0 := by
    have h := cPlane_real α j 0 0
    simp only [Complex.ofReal_zero] at h
    rw [h,Complex.conj_ofReal]
  have hp := Complex.conj_cpow (cSquare j x y) ((-α/2:ℝ):ℂ)
    (Complex.arg_lt_pi_iff.mpr (Or.inl (ht.pos hδ j).le)).ne
  have he : cSquare j (conj x) (conj y) = conj (cSquare j x y) := by
    simp only [cSquare,map_add,map_pow,Complex.conj_ofReal]
  rw [cImage,cImage,map_sub,hz,sub_left_inj,cPlane,cPlane,he,hp,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]

theorem wave_conj (k x : ℝ) : wave (-k) x = conj (wave k x) := by
  simp only [wave,← Complex.exp_conj,Complex.ofReal_neg,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal]
  ring_nf

theorem wave_neg_pair (k x : ℝ) : wave (-k) (-x) = wave k x := by
  simp only [wave,Complex.ofReal_neg]
  ring_nf

end GsqgSingular.Riesz
namespace GsqgSingular.PeriodicYoung

variable {α δ s : ℝ} {Y : ℂ} {f : Field}

theorem integral_reflect {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableNeg E] {μ : Measure E} (hp : MeasurePreserving Neg.neg μ μ)
    {A : Set E} (hs : ∀ x, -x ∈ A ↔ x ∈ A)
    (F : E → ℂ) : (∫ x in A, F x ∂μ) = ∫ x in A, F (-x) ∂μ := by
  have h := hp.setIntegral_preimage_emb measurableEmbedding_neg F A
  rw [show Neg.neg ⁻¹' A = A from Set.ext hs] at h
  exact h.symm

theorem lineKernel_neg (α δ : ℝ) (n : ℤ) (s : ℝ) (Y : ℂ) :
    lineKernel α δ (-n) (-s) (-Y) = lineKernel α δ n s Y := by
  unfold lineKernel
  congr 1
  rw [integral_reflect (μ:=volume) (A:=Icc (-π) π) (Measure.measurePreserving_neg _)
    (fun x => by simp only [mem_Icc,← abs_le,abs_neg])]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [traceMode,osc_real,Int.cast_neg,Riesz.wave_neg_pair]
  simp only [Complex.ofReal_neg,
    show (δ:ℂ)*(-Y) - -(s:ℂ) = -(δ*Y-s) by ring,Riesz.complexGreen_neg]

theorem lineKernel_conj (hδ : 0 < δ) (hd : δ ≤ 1) (hs : |s| ≤ δ/8)
    (hy : Y ∈ domain) (α : ℝ) (n : ℤ) :
    lineKernel α δ (-n) s (conj Y) = conj (lineKernel α δ n s Y) := by
  simp only [lineKernel,Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have h := Riesz.complexGreen_conj α hδ (separated hδ hd hs (strip_real hδ (abs_le.mpr hx)) hy)
  simp only [map_sub,map_mul,Complex.conj_ofReal] at h
  simp only [traceMode,osc_real,Int.cast_neg,Riesz.wave_conj,h,map_mul]

theorem source_neg (δ : ℝ) (q : Point) : -q ∈ source δ ↔ q ∈ source δ := by
  have h (q : Point) : q ∈ source δ ↔ |q.1| ≤ π ∧ |q.2| ≤ δ/8 := by
    rw [abs_le,abs_le]
    exact ⟨fun hq => ⟨⟨hq.1.1,hq.2.1⟩,⟨hq.1.2,hq.2.2⟩⟩,
      fun hq => ⟨⟨hq.1.1,hq.2.1⟩,⟨hq.1.2,hq.2.2⟩⟩⟩
  simp only [h,Prod.fst_neg,Prod.snd_neg,abs_neg]

theorem mode_neg (α δ : ℝ) (hf : ∀ᵐ q ∂volume.restrict (source δ), f (-q) = f q)
    (n : ℤ) (Y : ℂ) : mode α δ f (-n) (-Y) = mode α δ f n Y := by
  unfold mode
  congr 1
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [integral_reflect hp (source_neg _)]
  refine integral_congr_ae ?_
  filter_upwards [hf] with q hq
  simp only [modeDensity,hq,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,Riesz.wave_neg_pair,lineKernel_neg]

theorem mode_conj (hδ : 0 < δ) (hd : δ ≤ 1) (hy : Y ∈ domain)
    (α : ℝ) (f : Field) (n : ℤ) :
    mode α δ f (-n) (conj Y) = conj (mode α δ f n Y) := by
  simp only [mode,Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  refine setIntegral_congr_fun (source_measurable _) fun q hq => ?_
  simp only [modeDensity,map_mul,Complex.conj_ofReal,Int.cast_neg,Riesz.wave_conj,
    lineKernel_conj hδ hd (source_vertical hq) hy]

end GsqgSingular.PeriodicYoung
