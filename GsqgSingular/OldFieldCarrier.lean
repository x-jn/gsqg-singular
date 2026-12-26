/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSelected
public import GsqgSingular.OldFieldSlices

@[expose] public section

/-!
# A family with a nonzero wave on the actual graph

The estimates are uniform along the selected spectral branch. The vertical
derivative bound follows from the Lipschitz bound on the two closed bands,
including at the endpoints. No arbitrary extension of a label jet is used.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open GraphLevel GraphKernel

variable {α e f μ K t y : ℝ} {φ a lam : ℝ → ℝ}
    {u : ℝ → ℂ} {I : Set ℝ}

def carrier (a : ℝ → ℝ) (u : ℝ → ℂ) (z : Event) :=
  a z.1.1 * firstWave u (z.1.2,z.2)

theorem carrier_smooth {m : ℕ∞ω} (ha : ContDiffOn ℝ m a I) (hm : m ≤ ∞)
    (h : Band.SmoothWave e φ (α-1) f μ u) :
    ContDiffOn ℝ m (carrier a u) (shape I (bands e)) := by
  have hc : ContDiff ℝ m (fun z : Event => firstWave u (z.1.2,z.2)) :=
    ((firstWave_smooth h.smooth).of_le hm).comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hA : ContDiffOn ℝ m (fun z : Event => a z.1.1) (shape I (bands e)) :=
    ha.comp (contDiffOn_fst.fst) (fun _ hw => hw.1.1)
  exact hA.mul hc.contDiffOn

theorem carrier_vertical (he : 0 < e) (he' : e ≤ 1/10) (hK : Band.JetBound e u 1 K)
    (hc : ContDiffOn ℝ 1 (carrier a u) (shape I (bands e)))
    (ht : t ∈ I) (x : ℝ) (hy : y ∈ bands e) :
    ‖fderivWithin ℝ (carrier a u) (shape I (bands e)) ((t,x),y) ((0,0),1)‖ ≤
      |a t| * (4*K) := by
  let g := fun y => carrier a u ((t,x),y)
  have hw : ((t,x),y) ∈ shape I (bands e) := ⟨⟨ht,trivial⟩,hy⟩
  have hd : HasDerivWithinAt g
      (fderivWithin ℝ (carrier a u) (shape I (bands e)) ((t,x),y) ((0,0),1)) (bands e) y :=
    (hc.differentiableOn one_ne_zero _ hw).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t := shape I (bands e)) y
      (((hasDerivAt_const y ((t,x) : ℝ × ℝ)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ h => ⟨hw.1,h⟩)
  have hn : (𝓝[bands e \ {y}] y).NeBot := by
    rw [← accPt_principal_iff_nhdsWithin,← uniqueDiffWithinAt_iff_accPt]
    exact unique_bands he y hy
  refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd).norm ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z-y ≠ 0 := sub_ne_zero.mpr (show z ≠ y from hz.2)
  rw [Real.norm_eq_abs,slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr hne)]
  unfold g carrier
  dsimp only
  rw [← mul_sub,abs_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((firstWave_lipschitz u x z y).trans ?_) (abs_nonneg _)
  linarith only [jet_lipschitz he he' hK hz.1 hy]

theorem carrier_admissible (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hK : Band.JetBound e u 1 K)
    (ha : ContDiffOn ℝ 1 a I) (hs : ∀ t ∈ I, |a t| * (2+4*K) ≤ 1/16) :
    Admissible e I (signedDensity φ) (carrier a u) := by
  have hc := carrier_smooth ha (by simp) h
  refine admissible_of_bump hp he he' hc ?_
  rintro ⟨⟨t,x⟩,y⟩ hw
  have ht : t ∈ I := hw.1.1
  have hy : y ∈ bands e := hw.2
  have hb : |firstWave u (x,y)| ≤ 2 :=
    (firstWave_bound u x y).trans
      (mul_le_of_le_one_right zero_le_two (h.upper y (hy.elim Or.inr Or.inl)))
  have hz : |carrier a u ((t,x),y)| ≤ |a t| * 2 := by
    rw [carrier,abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  exact (add_le_add hz (carrier_vertical he he' hK hc ht x hy)).trans
    ((mul_add _ _ _).symm.le.trans (hs _ ht))

theorem carrier_odd (h : Band.SmoothWave e φ (α-1) f μ u) (a : ℝ → ℝ)
    (t x y : ℝ) (hy : y ∈ bands e) :
    carrier a u ((t,-x),-y) = -carrier a u ((t,x),y) := by
  simp only [carrier,firstWave_odd x y (h.symmetry y (hy.elim Or.inr Or.inl)),mul_neg]

theorem carrier_periodic (a : ℝ → ℝ) (u : ℝ → ℂ) (t y : ℝ) (n : ℕ) :
    Function.Periodic (fun x => carrier a u ((t,x),y)) (2*π*n) := by
  have h : Function.Periodic (fun x => carrier a u ((t,x),y)) (2*π) :=
    fun x => congrArg (a t * ·) (firstWave_periodic u x y)
  simpa only [nsmul_eq_mul,mul_comm (n:ℝ)] using h.nat_mul n

def sheet (φ : ℝ → ℝ) (f : ℝ) (u : ℝ → ℂ) (r : ℝ) :=
  slice (GraphLevel.W (signedDensity φ) (fun _ => f) (carrier (fun _ => r) u)) 0

theorem carrier_test {r : ℝ}
    (A : Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) (carrier (fun _ => r) u))
    (f d : ℝ) : Tested e φ u f r 0 (sheet φ f u r) d := by
  refine Or.inr ⟨_,0,_,right_mem_Icc.mpr (by norm_num),A,fun _ _ => rfl,?_⟩
  intro X _ y _
  simp [carrier]

theorem sheet_bounds {r : ℝ}
    (A : Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) (carrier (fun _ => r) u))
    (hp : Band.Bump e φ) (f : ℝ) :
    Uniform 1 (sheet φ f u r) ∧ Flat (sheet φ f u r) 0 ∧
    ∀ z, sheet φ f u r z ∈ Icc 0 1 := by
  have hz : (0:ℝ) ∈ Icc (-(1:ℝ)) 0 := by simp
  obtain ⟨h₁,h₂⟩ := slice_input hp A (uniqueDiffOn_Icc (by norm_num)) hz (fun _ => f)
  have h₃ := (graph_flat A (normalized hp A.narrow) hz (fun _ => f) 1).2
  exact ⟨⟨h₁,fun z => abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans
    (h₂ z).1,(h₂ z).2⟩⟩,h₃.flat (by norm_num) (by norm_num),h₂⟩

end GsqgSingular.OldField
end
