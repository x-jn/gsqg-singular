/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentFlow

@[expose] public section

/-!
# The retarded integral along the true flow

The source can have merely continuous dependence on time, including
all its spatial derivatives. The material equation is proved at both
endpoints using one-sided derivatives.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow

variable {T t : ℝ} {U : Velocity} {F G : Path}

theorem primitive_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → Point → E} (hT : 0 ≤ T)
    (hf : Continuous (fun p : Icc 0 T × Point => f p.1 p.2)) :
    Continuous (fun p : Icc 0 T × Point => ∫ s in Icc 0 p.1.val, f s p.2) := by
  let g := fun x s => f (projIcc 0 T hT s) x
  have hc : Continuous g.uncurry :=
    hf.comp (((continuous_projIcc (h := hT)).comp continuous_snd).prodMk continuous_fst)
  have hp := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hc
  refine (hp.comp (continuous_snd.prodMk continuous_fst.subtypeVal)).congr ?_
  intro p
  change (∫ s in 0..p.1.val, g p.2 s) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le p.1.property.1]
  refine intervalIntegral.integral_congr ?_
  intro s hs
  rw [uIcc_of_le p.1.property.1] at hs
  simp [g, projIcc_of_mem hT (show s ∈ Icc 0 T from ⟨hs.1,hs.2.trans p.1.property.2⟩)]

def primitive (G : Path) : Path := fun t x => ∫ s in Icc 0 t, G s x

theorem primitive_family (hT : 0 ≤ T) (hg : Family (fun s : Icc 0 T => G s)) :
    Family (fun t : Icc 0 T => primitive G t) := by
  have hs (p : Icc 0 T) := family_restrict hg (Icc_subset_Icc_right p.property.2)
  intro n
  refine ⟨fun p => time_smooth (F := G) (hs p), ?_⟩
  intro k _
  refine (primitive_continuous (f := fun s => iteratedFDeriv ℝ k (G s)) hT
    ((hg k).jet k le_rfl)).congr ?_
  intro w
  have hi := (time_jet_continuous (hs w.1) k w.2).integrableOn_compact (μ := volume) isCompact_Icc
  ext v
  rw [ContinuousMultilinearMap.integral_apply hi]
  exact ((time_integral (hs w.1) w.2).2 k v).symm

theorem primitive_rate {f : ℝ → ℝ} (ht : t ∈ Icc 0 T) (hf : ContinuousOn f (Icc 0 T)) :
    HasDerivWithinAt (fun r => ∫ s in Icc 0 r, f s) (f t) (Icc 0 T) t := by
  have hT := ht.1.trans ht.2
  let g := fun s => f (projIcc 0 T hT s)
  have hc : Continuous g := hf.domRestrict.comp (continuous_projIcc (h := hT))
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : f s = g s := by
    unfold g
    rw [projIcc_of_mem hT hs]
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [he _ ht]
  refine hd.hasDerivWithinAt.congr_of_mem (fun r hr => ?_) ht
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.1]
  exact fun s hs => he s ⟨hs.1, hs.2.trans hr.2⟩

def duhamel (h : Regular T U) (G : Path) : Path := fun t x =>
  if ht : t ∈ Icc 0 T then ∫ s in Icc 0 t, G s (track h ⟨t,ht⟩ s x) else 0

theorem duhamel_eq (h : Regular T U) (G : Path) (q : Icc 0 T) :
    duhamel h G q = fun x => ∫ s in Icc 0 q.val, G s (track h q s x) :=
  funext (fun _ => dite_eq_left q.property)

theorem duhamel_zero (h : Regular T U) (G : Path) : duhamel h G 0 = 0 := by
  funext x
  rw [duhamel, dite_eq_left (left_mem_Icc.mpr h.positive.le)]
  simp

theorem duhamel_trace (h : Regular T U) (G : Path) (q : Icc 0 T) (x : Point)
    (ht : t ∈ Icc 0 T) :
    duhamel h G t (track h q t x) = ∫ s in Icc 0 t, G s (track h q s x) := by
  rw [duhamel, dite_eq_left ht]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact congrArg (G s) (flow_trans h q ⟨t,ht⟩ ⟨s,hs.1,hs.2.trans ht.2⟩ x)

theorem duhamel_family (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (hg : Family (fun s : Icc 0 T => G s)) :
    Family (fun t : Icc 0 T => duhamel h G t) := by
  let p := start h
  let J : Path := fun s => G s ∘ track h p s
  have hj : Family (fun s : Icc 0 T => J s) := hg.comp (track_family h hu p)
  have hp := primitive_family h.positive.le hj
  have hb := family_flow (P := Icc 0 T) (U := fun _ => U) (fun _ => h)
    (hu.reindex continuous_snd) continuous_id (continuous_const (y := p))
  convert hp.comp hb using 1
  funext q x
  have he := duhamel_trace h G p (flow h q p x) q.property
  have hx : track h p q (flow h q p x) = x :=
    (flow_trans h q p q x).trans (flow_identity h q x)
  rw [hx] at he
  exact he

theorem duhamel_material (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (hg : Family (fun s : Icc 0 T => G s)) (ht : t ∈ Icc 0 T) (x : Point) :
    HasDerivWithinAt (fun s => duhamel h G s x)
      (G t x - fderiv ℝ (duhamel h G t) x (U t x)) (Icc 0 T) t := by
  let q : Icc 0 T := ⟨t,ht⟩
  let X := tracePath h q x
  let D := duhamel h G
  let c := fun s => D s (X s)
  have hx : X t = x := trace_start h q x
  have hX : Trajectory T U X := trace_solves h q x
  have hc : ContinuousOn X (Icc 0 T) := fun s hs => (hX s hs).continuousWithinAt
  have hD : Family (fun s : Icc 0 T => D s) := duhamel_family h hu hg
  have hcc : Continuous (fun s : Icc 0 T => c s) :=
    hD.continuous.comp (continuous_id.prodMk hc.domRestrict)
  have hG : ContinuousOn (fun s => G s (X s)) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hg.continuous.comp (continuous_id.prodMk hc.domRestrict))
  have hcd : HasDerivWithinAt c (G t x) (Icc 0 T) t := by
    have h₁ := primitive_rate ht hG
    rw [hx] at h₁
    exact h₁.congr_of_mem (fun _ hs => duhamel_trace h G q x hs) ht
  let B := fun s y => D s y - c s
  have hB : Family (fun s : Icc 0 T => B s) :=
    (hD.prod (Family.param hcc)).post (g := fun p : ℝ × ℝ => p.1-p.2) (contDiff_fst.sub contDiff_snd)
  have hbd := material_of_spatial (q := B) hB hX ht (fun _ _ => by simp [B,c])
  rw [hx] at hbd
  simp only [B, fderiv_sub_const] at hbd
  have hd := hbd.add hcd
  rw [show ((fun s => D s x - c s) + c) = (fun s => D s x) by
    funext s; exact sub_add_cancel _ _, neg_add_eq_sub] at hd
  exact hd

end GsqgSingular.BareTangent
