/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszComplex

@[expose] public section

/-!
# Holomorphic changes of a separated complex argument
-/

noncomputable section
open Set Real Filter
open scoped Topology
namespace GsqgSingular.Riesz

variable {α δ : ℝ}

theorem complexGreen_continuousOn {T : Type*} [TopologicalSpace T]
    {x y : T → ℂ} {U : Set T} (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hx : ContinuousOn x U) (hy : ContinuousOn y U)
    (ht : ∀ z ∈ U, Tube δ (x z) (y z)) :
    ContinuousOn (fun z => complexGreen α (x z) (y z)) U := by
  refine continuousOn_const.add (continuousOn_tsum (f:=fun j z => cImage α j (x z) (y z))
    ?_ (majorant_sum ha δ).summable (fun j z hz => cImage_majorant ha hb hδ (ht z hz) j))
  intro j z hz
  have hc : ContinuousOn (fun z => cSquare j (x z) (y z)) U :=
    ((hx.add continuousOn_const).pow 2).add ((hy.add continuousOn_const).pow 2)
  have hp := (Complex.hasStrictDerivAt_cpow_const (c:=((-α/2:ℝ):ℂ))
    (Complex.mem_slitPlane_iff.mpr (Or.inl ((ht z hz).pos hδ j)))).hasDerivAt.continuousAt
  exact (continuousWithinAt_const.mul (hp.comp_continuousWithinAt_of_eq (hc z hz) rfl)).sub
    continuousWithinAt_const

theorem complexGreen_holomorphic {x y : ℂ → ℂ} {U : Set ℂ}
    (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hu : IsOpen U)
    (hx : DifferentiableOn ℂ x U) (hy : DifferentiableOn ℂ y U)
    (ht : ∀ z ∈ U, Tube δ (x z) (y z)) :
    DifferentiableOn ℂ (fun z => complexGreen α (x z) (y z)) U := by
  refine (differentiableOn_const (periodicGreen α 0:ℂ)).add (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun j z => cImage α j (x z) (y z)) (majorant_sum ha δ).summable ?_ hu
    (fun j z hz => cImage_majorant ha hb hδ (ht z hz) j))
  intro j z hz
  have hd : DifferentiableAt ℂ (fun z => cSquare j (x z) (y z)) z :=
    (((hx.differentiableAt (hu.mem_nhds hz)).add_const ((lattice j).1:ℂ)).pow 2).add
      (((hy.differentiableAt (hu.mem_nhds hz)).add_const ((lattice j).2:ℂ)).pow 2)
  exact (((hd.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl ((ht z hz).pos hδ j)))).const_mul
    (GraphKernel.greenConstant α:ℂ)).sub_const _).differentiableWithinAt

end GsqgSingular.Riesz
