/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSlice

@[expose] public section

/-!
# Row transform and the scaled periodic potential for a general field
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open GraphLevel (periodicKernel periodCell periodInterval cellIntegrand cellPotential physical)

variable {α δ L : ℝ} {n : ℤ} {f : Field}

def verticalRow (α δ Y : ℝ) (q : Point) : ℝ := periodicKernel α δ q.1 (Y-q.2)

theorem verticalRow_integrable (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (L Y : ℝ) :
    IntegrableOn (verticalRow α δ Y) (periodCell L) := by
  have hm : IsCompact (periodCell L) := isCompact_Icc.prod isCompact_Icc
  have ht : Continuous (GraphLevel.verticalReflection Y) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have h₁ := (((GraphLevel.torus_kernel ha hu).scaled_locally (δ^α) hδ)).integrableOn_isCompact
    (hm.image ht)
  exact ((GraphLevel.verticalReflection_preserves Y).integrableOn_image
      (GraphLevel.verticalReflection Y).measurableEmbedding).mp h₁

theorem verticalRow_ae (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (Y : ℝ) :
    ∀ᵐ y : ℝ, (∫ r in periodInterval L, (verticalRow α δ Y (r,y):ℂ) * wave (δ*n) r) =
      (periodicBlock (α-1) L (δ*n) (Y-y):ℂ) := by
  have he : ∀ᵐ y : ℝ, ∀ i : ℤ, Y-y-i • L ≠ 0 := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [volume.ae_ne (Y-i • L)] with y h
    exact fun h₁ => h (by linarith)
  filter_upwards [he] with y hy
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc hL (Y-y) (-(L/2))
  have hv : |Y-y-i • L| ≤ L/2 := abs_le.mpr ⟨hi.1.le,hi.2.trans_eq (by ring)⟩
  have h₁ (r : ℝ) : Function.Periodic (periodicKernel α δ r) L :=
    (GraphLevel.torus_kernel ha hu).scaled_vertical _ hper r
  have h₂ : Function.Periodic (periodicBlock (α-1) L (δ*n)) L := periodFold_periodic _ _
  rw [← h₂.sub_zsmul_eq (x:=Y-y) i,
    ← periodicMode_eq_periodicBlock ha hu hδ hL hper hn hv (hy i),periodicMode]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  change (periodicKernel α δ r (Y-y):ℂ) * wave (δ*n) r =
    wave (δ*n) r * (periodicKernel α δ r (Y-y-i • L):ℂ)
  rw [(h₁ r).sub_zsmul_eq,mul_comm]

theorem scaled_potential (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hf : SmoothPeriodic f) (x Y : ℝ) :
    δ^α * Synthesis.potential α f (x,δ*Y) =
      δ^2 * ∫ q in periodCell L, verticalRow α δ Y q * f (x-δ*q.1,δ*q.2) := by
  let w : Field := fun z => f (δ • z)/δ^α
  let z : Point := (x,δ*Y)
  have hp : physical (δ^α) δ w = f := by
    funext u
    simp only [physical,w,smul_inv_smul₀ hδ.ne',mul_div_cancel₀ _ (by positivity : δ^α ≠ 0)]
  have hw (t : ℝ) : Function.Periodic (fun y => w (t,y)) L := by
    intro y
    have he : δ • (t,y+L) = δ • (t,y) + lattice (0,1) := by
      ext <;> simp [lattice,mul_add,hper]
    simp only [w,he]
    rw [hf.2]
  have hc : Continuous w :=
    (hf.1.continuous.comp (continuous_id.const_smul δ)).div_const _
  have hq (q : Point) :
      cellIntegrand (periodicKernel α δ) w (δ⁻¹ • z) q =
        verticalRow α δ Y q * f (x-δ*q.1,δ*q.2) / δ^α := by
    have hs : δ • ((δ⁻¹ • z).1-q.1,q.2) = (x-δ*q.1,δ*q.2) := by
      ext <;> simp [z,mul_sub,mul_inv_cancel_left₀ hδ.ne']
    simp only [cellIntegrand,w,hs,verticalRow,Prod.smul_snd,z,smul_eq_mul,
      inv_mul_cancel_left₀ hδ.ne',mul_div_assoc]
  have hi : IntegrableOn (cellIntegrand (periodicKernel α δ) w (δ⁻¹ • z)) (periodCell L) := by
    rw [funext hq]
    have ht : Continuous (fun q : Point => f (x-δ*q.1,δ*q.2)) :=
      hf.1.continuous.comp (by fun_prop)
    exact ((verticalRow_integrable ha hu hδ L Y).mul_continuousOn ht.continuousOn
      (isCompact_Icc.prod isCompact_Icc)).div_const _
  have he := (GraphLevel.torus_kernel ha hu).physical_potential (w:=w) (a:=δ^α)
    hδ hL hper hw hc (hp.symm ▸ hf) z hi
  change Synthesis.potential α (physical (δ^α) δ w) z =
    δ^2 * ∫ q in periodCell L, cellIntegrand (periodicKernel α δ) w (δ⁻¹ • z) q at he
  simp_rw [hp,hq,integral_div] at he
  change δ^α * Synthesis.potential α f z = _
  rw [he,mul_left_comm,mul_div_cancel₀ _ (by positivity : δ^α ≠ 0)]

end GsqgSingular.Riesz
