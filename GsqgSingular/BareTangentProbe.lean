/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentTime
public import GsqgSingular.BareTangentAffine

@[expose] public section

/-!
# Affine probes along a characteristic

For each endpoint we vary the base characteristic by the linearized
dynamics. The time derivative of this probe is the affine residue.
Only the resulting integral is differentiated in the spatial parameter.
-/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Asymptotics
namespace GsqgSingular.BareTangent
open TorusFlow

variable {a b t c : ℝ} {F : Path} {U : Velocity} {X : ℝ → Point}
variable {L : ℝ → Point →L[ℝ] Point}

/-- Chain rule using continuous spatial derivatives and a time
derivative at the fixed spatial test point. -/
theorem spatial_chain (hf : Family (fun s : Icc a b => F s)) (ht : t ∈ Ioo a b)
    {v : Point} (hx : HasDerivAt X v t)
    (hc : HasDerivAt (fun s => F s (X t)) c t) :
    HasDerivAt (fun s => F s (X s)) (c + fderiv ℝ (F t) (X t) v) t := by
  let D := fderiv ℝ (F t) (X t)
  have hcont : ContinuousOn (fun z : ℝ × Point => fderiv ℝ (F z.1) z.2)
      (Icc a b ×ˢ (univ : Set Point)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.deriv.continuous.comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk continuous_subtypeVal.snd)
  have hrem : (fun s => F s (X s) - F s (X t) - D (X s - X t))
      =o[𝓝 t] fun s => X s - X t := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
      (hcont (t,X t) ⟨Ioo_subset_Icc_self ht,trivial⟩) ε hε
    filter_upwards [Icc_mem_nhds ht.1 ht.2, ball_mem_nhds t hδ,
      hx.continuousAt.preimage_mem_nhds (ball_mem_nhds (X t) hδ)] with s hs hst hxs
    have hd₁ (z) (_ : z ∈ ball (X t) δ) :
        HasFDerivWithinAt (F s) (fderiv ℝ (F s) z) (ball (X t) δ) z :=
      ((hf.slice ⟨s,hs⟩).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
    have hd₂ (z : Point) (hz : z ∈ ball (X t) δ) : ‖fderiv ℝ (F s) z - D‖ ≤ ε := by
      rw [← dist_eq_norm]
      refine (hd (x := (s,z)) ⟨hs,trivial⟩ ?_).le
      rw [Prod.dist_eq]
      exact max_lt hst hz
    exact (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd₁ hd₂
      (mem_ball_self hδ) hxs
  have hR := hrem.trans_isBigO hx.differentiableAt.isBigO_sub
  have hD : HasDerivAt (D ∘ X) (D v) t := D.hasFDerivAt.comp_hasDerivAt t hx
  refine HasDerivAt.of_isLittleO (((hR.add hD.isLittleO).add hc.isLittleO).congr' ?_
    EventuallyEq.rfl)
  filter_upwards with s
  simp only [Function.comp_apply, map_sub, smul_add, D]
  abel

def probe (X : ℝ → Point) (L : ℝ → Point →L[ℝ] Point) (s : ℝ) (y : Point) : Point :=
  X s + L s y

def source (U : Velocity) (F : Path) (X : ℝ → Point) (L : ℝ → Point →L[ℝ] Point) : Path :=
  fun s => residue (U s) (F s) (X s) ∘ probe X L s

theorem probe_jet {f : Field} (hf : ContDiff ℝ ∞ f) (x : Point) (P : Point →L[ℝ] Point)
    {k : ℕ} (v : Fin k → Point) :
    iteratedFDeriv ℝ k (fun y => f (x + P y)) 0 v =
      iteratedFDeriv ℝ k f x (fun i => P (v i)) := by
  have hf' : ContDiff ℝ ∞ (fun z => f (x+z)) := hf.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ k ((fun z => f (x+z)) ∘ P) 0 v = _
  rw [P.iteratedFDeriv_comp_right hf' 0 (by simp), iteratedFDeriv_comp_add_left,
    map_zero, add_zero]
  rfl

theorem probe_family (hX : ContinuousOn X (Icc a b)) (hL : ContinuousOn L (Icc a b)) :
    Family (fun s : Icc a b => probe X L s) := by
  have hx := Family.param (E := Point) hX.domRestrict
  have hl := Family.param (E := Point) hL.domRestrict
  have hi : Family (fun _ : Icc a b => fun y : Point => y) := Family.constant contDiff_id
  have hw := (hl.prod hi).post (g := fun p => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd)
  exact (hx.prod hw).post (g := fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)

theorem source_family (hf : Family (fun s : Icc a b => F s))
    (hu : Family (fun s : Icc a b => U s)) (hX : ContinuousOn X (Icc a b))
    (hL : ContinuousOn L (Icc a b)) :
    Family (fun s : Icc a b => source U F X L s) := by
  have hx := Family.param (E := Point) hX.domRestrict
  have hp := probe_family hX hL
  have h₁ := (hp.prod hx).post (g := fun p => p.1 - p.2) (contDiff_fst.sub contDiff_snd)
  have h₂ := ((hu.deriv.comp hx).prod h₁).post (g := fun p => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd)
  have h₃ := ((hu.comp hx).prod h₂).post (g := fun p => p.1 + p.2)
    (contDiff_fst.add contDiff_snd)
  have h₄ := (h₃.prod (hu.comp hp)).post (g := fun p => p.1 - p.2)
    (contDiff_fst.sub contDiff_snd)
  have h₅ := ((hf.deriv.comp hp).prod h₄).post (g := fun p => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd)
  convert h₅ using 1
  funext s y
  exact residue_eq (hu.slice s) _ _ _

theorem probe_transport (hf : Family (fun s : Icc a b => F s))
    (hu : Family (fun s : Icc a b => U s)) (ht : t ∈ Ioo a b)
    (hX : HasDerivAt X (U t (X t)) t)
    (hL : ∀ y, HasDerivAt (fun s => L s y) (fderiv ℝ (U t) (X t) (L t y)) t)
    (hd : ∀ x, HasDerivAt (fun s => F s x) (-(fderiv ℝ (F t) x (U t x))) t) (y : Point) :
    HasDerivAt (fun s => F s (probe X L s y)) (source U F X L t y) t := by
  have hp := spatial_chain hf ht (hX.add (hL y)) (hd _)
  refine hp.congr_deriv ?_
  have hr : ContDiff ℝ ∞ (U t) := hu.slice ⟨t,Ioo_subset_Icc_self ht⟩
  simp only [source, Function.comp_apply, residue_eq hr,
    probe, Pi.add_apply, add_sub_cancel_left, map_sub, map_add]
  abel

end GsqgSingular.BareTangent
