/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSheet
public import GsqgSingular.LateProfileScales
public import GsqgSingular.LateProfileSnapshot
public import GsqgSingular.WaveClockGraph

@[expose] public section

/-!
# Admissibility of the complete correction

Only the evaluated graph must be small. In particular this does not
impose a smallness condition on an analytic norm divided by the
initial amplitude.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ContDiff
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates

variable {e l t : ℝ} {I : Set ℝ} {Z : Event → ℝ} {φ : ℝ → ℝ}

theorem thin_of_rescale (hl : l ≠ 0) (h : Bounded (domain e) 1 (1/32) (rescale Z t l)) :
    Thin e Z t := by
  intro x y hy
  have hb := h.bound 0 (Nat.zero_le _) (x/l,y) ⟨trivial,hy⟩
  rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hb
  simpa only [rescale,mul_div_cancel₀ _ hl] using hb

theorem admissible_of_rescale (hφ : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hz : ContDiffOn ℝ 1 Z (shape I (bands e)))
    (hs : ∀ t ∈ I, ∃ l : ℝ, l ≠ 0 ∧ Bounded (domain e) 1 (1/32) (rescale Z t l)) :
    Admissible e I (signedDensity φ) Z := by
  apply admissible_of_bump hφ he he' hz
  rintro ⟨⟨t,x⟩,y⟩ hp
  obtain ⟨l,hl,hf⟩ := hs t hp.1.1
  have hf₀ := thin_of_rescale hl hf x y hp.2
  let z : Point := (x/l,y)
  let v : Point := (0,1)
  let Q (q : Point) := ((t,l*q.1),q.2)
  have hmem : z ∈ domain e := ⟨trivial,hp.2⟩
  have hq : Q z = ((t,x),y) := by simp [Q,z,mul_div_cancel₀ _ hl]
  have hv : ‖v‖ = 1 := by simp [v,Prod.norm_def]
  have hmap : MapsTo Q (domain e) (shape I (bands e)) :=
    fun _ h => ⟨⟨hp.1.1,trivial⟩,h.2⟩
  have δ := hasFDerivWithinAt_id (𝕜 := ℝ) (s := domain e) z
  have hd := (hz.differentiableOn one_ne_zero _ (hmap hmem)).hasFDerivWithinAt.comp z
    (((hasFDerivAt_const t z).hasFDerivWithinAt.prodMk (δ.fst.const_smul l)).prodMk δ.snd) hmap
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hh := hf.bound 1 le_rfl z hmem
  rw [norm_iteratedFDerivWithin_one _ (hu z hmem)] at hh
  have hdv := ((fderivWithin ℝ (rescale Z t l) (domain e) z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg v))
  rw [hv,mul_one] at hdv
  change ‖fderivWithin ℝ (Z ∘ Q) (domain e) z v‖ ≤ _ at hdv
  rw [hd.fderivWithin (hu z hmem)] at hdv
  refine (add_le_add hf₀ ?_).trans (by norm_num : (1:ℝ)/32+1/32 ≤ 1/16)
  simpa [v,hq] using hdv

namespace Lattice
open Horizontal.Capped LateGraph
open GraphLevel.Lattice (Evolves dx)

variable {P : Moving} {G : Grid} {K a T : ℝ} {m n : ℕ}
  {u v : P.Paths G K (Horizontal.VerticalJet.domain e) m}
  {σ ν : ℝ → ℝ} {b : Event → ℝ}

theorem graph_sheet (hm : 0 < m) (hs : σ t ∈ Icc P.a 0)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (b : Event → ℝ) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    Primitive.graph b (sheet σ u) ((t,x),y) = b ((t,x),y) + sheet σ v ((t,x),y) := by
  change b ((t,x),y) + deriv (fun r => sheet σ u ((t,r),y)) x = _
  rw [(horizontal u (n := 0) hm hs x hy).deriv,sheet_eq _ hs,field_dx (n := 0) hm hx _ _ hy,
    sheet_eq v hs]

theorem graph_rescale (hm : 0 < m) (hs : σ t ∈ Icc P.a 0)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (b : Event → ℝ) (l : ℝ) :
    EqOn (rescale (Primitive.graph b (sheet σ u)) t l)
      (rescale b t l + rescale (sheet σ v) t l) (domain e) :=
  fun z hz => graph_sheet hm hs hx b (l*z.1) hz.2

theorem graph_joint
    {w : P.Paths G K (Horizontal.VerticalJet.domain e) n}
    (ha : P.a < 0) (he : 0 < e) (he' : e ≤ 1/10)
    (hm : 0 < m) (hs : MapsTo σ I (Icc P.a 0))
    (hσ : ContDiffOn ℝ 1 σ I)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (ht : Evolves v w)
    (hb : ContDiffOn ℝ 1 b (shape I (bands e))) :
    ContDiffOn ℝ 1 (Primitive.graph b (sheet σ u)) (shape I (bands e)) := by
  let Q (z : Event) : Event := ((σ z.1.1,z.1.2),z.2)
  have hc : ContDiffOn ℝ 1 Q (shape I (bands e)) :=
    (((hσ.comp (s := shape I (bands e)) contDiffOn_fst.fst (fun _ hz => hz.1.1)).prodMk
      contDiffOn_fst.snd).prodMk contDiffOn_snd)
  have hmap : MapsTo Q (shape I (bands e)) (shape (Icc P.a 0) (bands e)) :=
    fun _ hz => ⟨⟨hs hz.1.1,trivial⟩,hz.2⟩
  apply (hb.add ((ht.joint ha he he' hm).comp hc hmap)).congr
  exact fun z hz => graph_sheet hm (hs hz.1.1) hx b z.1.2 hz.2

theorem scalar_graph_time (hz : ContDiffOn ℝ 1 Z (shape I (bands e)))
    (ht : t ∈ I) {z : Point} (hz' : z ∈ domain e) (l : ℝ) :
    HasDerivWithinAt (fun s => Z ((s,l*z.1),z.2)) (graphDot e I Z t l z) I t := by
  have hd := (hz.differentiableOn one_ne_zero ((t,l*z.1),z.2) ⟨⟨ht,trivial⟩,hz'.2⟩).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt (t := shape I (bands e)) t
    ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t (l*z.1))).prodMk
      (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h => ⟨⟨h,trivial⟩,hz'.2⟩)

theorem graph_time
    {w : P.Paths G K (Horizontal.VerticalJet.domain e) n}
    (hm : 0 < m) (hs : MapsTo σ I (Icc P.a 0))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hσ : HasDerivWithinAt σ (ν t) I t)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (hd : Evolves v w)
    (hb : ContDiffOn ℝ 1 b (shape I (bands e)))
    (hg : ContDiffOn ℝ 1 (Primitive.graph b (sheet σ u)) (shape I (bands e)))
    (l : ℝ) :
    EqOn (graphDot e I (Primitive.graph b (sheet σ u)) t l)
      (graphDot e I b t l + ν t • rescale (sheet σ w) t l) (domain e) := by
  intro z hz
  have ha := scalar_graph_time hg ht hz l
  have hc := (scalar_graph_time hb ht hz l).add (physical_time hd hs ht hσ (l*z.1) hz.2)
  rw [← ha.derivWithin (hi t ht)]
  exact (hc.congr_of_mem (f₁ := fun r => Primitive.graph b (sheet σ u) ((r,l*z.1),z.2))
    (fun _ h => graph_sheet hm (hs h) hx b (l*z.1) hz.2) ht).derivWithin (hi t ht)

theorem graph_time_bound {C D : ℝ}
    {w : P.Paths G K (Horizontal.VerticalJet.domain e) n}
    (he : 0 < e) (he' : e ≤ 1/10) (hm : 0 < m) (hs : MapsTo σ I (Icc P.a 0))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hσ : HasDerivWithinAt σ (ν t) I t)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (hd : Evolves v w)
    (hb : ContDiffOn ℝ 1 b (shape I (bands e)))
    (hg : ContDiffOn ℝ 1 (Primitive.graph b (sheet σ u)) (shape I (bands e)))
    (hν : 0 ≤ ν t) (hC : 1 ≤ C) (hl : |l| ≤ C)
    (hb' : Bounded (domain e) n D (graphDot e I b t l)) :
    Bounded (domain e) n (D + ν t * (2^n * P.allowance (σ t) * ‖w‖ * C^n))
      (graphDot e I (Primitive.graph b (sheet σ u)) t l) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have h₀ : Realizes w ⟨σ t,hs ht⟩ (slice (sheet σ w) t) := by
    rw [slice_sheet _ (hs ht)]
    exact realizes_field w ⟨σ t,hs ht⟩
  have h₁ := fixed_bound he he' rfl h₀
  have hpos : 0 ≤ 2^n * P.W.w ⟨σ t,hs ht⟩ * ‖w‖ :=
    mul_nonneg (mul_nonneg (by positivity) (P.W.w_pos _).le) (norm_nonneg _)
  have h₂ := stretch_bound he hC hl hpos h₁
  exact (Primitive.add_bound hu hb' (scale_bound hu h₂ hν)).congr
    (graph_time hm hs hi ht hσ hx hd hb hg l)

end Lattice
end GsqgSingular.LateProfile
