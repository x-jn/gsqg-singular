/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetBundle

@[expose] public section

/-!
# Absolute reconstruction of all jointly shifted characters

A cofinal sequence of boxes is used only after the full unordered
series has been proved absolutely summable. In particular the
regrouping does not impose a summation order on the cutoff powers.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped Finset Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] {G : Grid} {C : ℤ → ℂ} {a : ℕ} {K ρ : ℝ}

theorem tensor_series {U : ι → ℤ → ℂ} {z : ι → ℂ}
    (hs : ∀ i, Summable (fun k => ‖U i k‖)) (hu : ∀ i, HasSum (U i) (z i)) :
    let F := fun v : ι → ℤ => ∏ i, U i (v i)
    Summable (fun v => ‖F v‖) ∧ HasSum F (∏ i, z i) := by
  classical
  intro F
  have h₀ (s : Finset (ι → ℤ)) : ∑ v ∈ s, ‖F v‖ ≤ ∏ i, ∑' k, ‖U i k‖ := by
    simp only [F,norm_prod]
    exact tensor_box (fun _ _ => norm_nonneg _) hs (fun _ => le_rfl) s
  have h := summable_of_sum_le (fun _ => norm_nonneg _) h₀
  let box := fun s : Finset ℤ => Fintype.piFinset fun _ : ι => s
  have hb : Tendsto box atTop atTop := by
    refine tendsto_atTop.2 fun S => ?_
    filter_upwards [eventually_ge_atTop (S.biUnion fun v => univ.image v)] with s hs₀
    intro v hv
    exact Fintype.mem_piFinset.mpr fun i => hs₀
      (mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩)
  have ht : Tendsto (fun s : Finset ℤ => ∑ v ∈ box s, F v) atTop (𝓝 (∏ i, z i)) := by
    simp only [box,F,Finset.sum_prod_piFinset]
    exact tendsto_finsetProd _ fun i _ => hu i
  have hf : Tendsto (fun s : Finset (ι → ℤ) => ∑ v ∈ s, F v) atTop
      (𝓝 (∑' v, F v)) := h.of_norm.hasSum
  have he := tendsto_nhds_unique (hf.comp hb) ht
  exact ⟨h,he ▸ h.of_norm.hasSum⟩

theorem joint_phase (G : Grid) (p : ℤ) (v : ι → ℤ) (x : ℝ) :
    GraphKernel.phase (G.freq (totalShift p v)*x) =
      GraphKernel.phase (G.freq p*x) * ∏ i, GraphKernel.phase (G.freq (v i)*x) := by
  rw [totalShift,G.freq_add,G.freq_sum,add_mul]
  simp only [GraphKernel.phase,Complex.ofReal_add,add_mul,Complex.exp_add,
    Finset.sum_mul,Complex.ofReal_sum,Complex.exp_sum]

theorem joint_series (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (p : ℤ) (j : ι → ℕ) (x : ℝ) :
    HasSum (fun v => GraphKernel.phase (G.freq (totalShift p v)*x) * jointCoefficient C j v)
      (GraphKernel.phase (G.freq p*x) * expansion G C x ^ (∑ i, j i)) := by
  let U := fun i n => GraphKernel.phase (G.freq n*x) * maskPower C (j i) n
  have hs (i) : Summable fun n => ‖U i n‖ :=
    (mask_series hK hρ (maskPower_cost hK hρ hc le_rfl (j i)).1 x).1
  have hu (i) : HasSum (U i) (expansion G C x ^ j i) :=
    maskPower_series hK hρ hc (fun _ => rfl) _ _
  have h := (tensor_series hs hu).2.mul_left (GraphKernel.phase (G.freq p*x))
  rw [prod_pow_eq_pow_sum] at h
  refine h.congr_fun fun v => ?_
  simp only [joint_phase,jointCoefficient,U,prod_mul_distrib,mul_assoc]

variable [DecidableEq ι] [Nonempty ι] {m : ℕ}

set_option maxHeartbeats 480000 in
theorem extracted_series (T : GraphKernel.Tuple ι m)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hc : Summable (windowCost G a K ρ C))
    (p : ℤ) (j : ι → ℕ) (x : ℝ)
    (hs : Summable fun v => ‖tupleDifference T G C j v‖) :
    let X := tupleDifference T G C j
    let F := fun n => GraphKernel.phase (G.freq n*x) • pushValue (totalShift p) X n
    let Z : (ι → ℤ) → Horizontal.VerticalJet.Jet (Horizontal.VerticalJet.domain T.ε) m := fun v =>
      (GraphKernel.phase (G.freq (totalShift p v)*x) * jointCoefficient C j v)
      • (T.shift (jointShift G v)).output
    Summable F ∧ HasSum Z ((∑' n, F n) +
      (GraphKernel.phase (G.freq p*x) * expansion G C x ^ (∑ i, j i)) • T.output) := by
  intro X F Z
  obtain ⟨h₀,h₁⟩ := push_series G (totalShift p) hs x
  have h₂ := (joint_series hK hρ hc p j x).smul_const T.output
  refine ⟨h₁.summable,?_⟩
  rw [show (∑' n, F n) = _ from h₁.tsum_eq]
  refine (h₀.hasSum.add h₂).congr_fun fun v => ?_
  simp only [Z,tupleDifference,smul_sub,smul_smul,sub_add_cancel]

end GsqgSingular.PacketBudget
