/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetInput
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

/-!
# Integrating the jointly shifted graph modes

The Green kernel majorant is separated from the summable weight on
the entire lattice of shift tuples. This proves integrability of the
physical masked product as well as the identity for its integral.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory Filter
open GraphKernel (Tuple modeDensity strip)

variable {ι : Type*} [Fintype ι] {G : Grid} {C : ℤ → ℂ} {a m : ℕ} {K ρ ε ω : ℝ}

theorem window_mono (hm : m ≤ a) (G : Grid) (K ρ : ℝ) (C : ℤ → ℂ) (n : ℤ) :
    windowCost G m K ρ C n ≤ windowCost G a K ρ C n := by
  unfold windowCost gridWeight multiplier
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hm)
      (Real.exp_pos _).le) (norm_nonneg _)

def shiftedCharge (G : Grid) (C : ℤ → ℂ) (j : ℕ) (ω k : ℝ) (u : Jet (domain ε) m)
    (n : ℤ) := ‖maskPower C j n‖ * A ω (k+G.freq n) u

theorem shifted_charge (hω : 0 ≤ ω) (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (j : ℕ) (k : ℝ) (u : Jet (domain ε) m) :
    Summable (shiftedCharge G C j ω k u) := by
  have hΩ : 1 ≤ 1+ω := le_add_of_nonneg_right hω
  have h : ω ≤ 1+ω := le_add_of_nonneg_left zero_le_one
  have hA := A_nonneg hω k u
  have hs := (maskPower_cost hK hρ hc le_rfl j).1
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (A_nonneg hω _ _)) ?_
    (hs.mul_right ((1+ω)^m * A ω k u))
  intro n
  unfold shiftedCharge
  have hp : P ω (G.freq n)^m ≤ (1+ω)^m * gridWeight G m K ρ n := by
    have hh := scaled_order hω hΩ h 0 m K ρ (G.freq n)
    rw [zero_add] at hh
    exact (le_mul_of_one_le_left (pow_nonneg (P_nonneg hω _) _)
      (gridWeight_one G 0 hK hρ n)).trans hh
  refine (mul_le_mul_of_nonneg_left ((GraphKernel.A_shift hω k (G.freq n) u).trans
      (mul_le_mul_of_nonneg_right hp hA)) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (window_mono hm _ _ _ _ _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hΩ) _) hA))
  rw [windowCost]
  exact le_of_eq (by ring)

def modalCharge (T : Tuple ι m) (G : Grid) (C : ℤ → ℂ) (j : ι → ℕ) (v : ι → ℤ) :=
  ∏ i, shiftedCharge G C (j i) T.ω (T.k i) (T.u i) (v i)

theorem modal_charge (T : Tuple ι m) (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (j : ι → ℕ) :
    Summable (modalCharge T G C j) := by
  let Y := fun i => shiftedCharge G C (j i) T.ω (T.k i) (T.u i)
  have hn (i n) : 0 ≤ Y i n := mul_nonneg (norm_nonneg _) (A_nonneg T.scale _ _)
  have hs (i) : Summable (Y i) := shifted_charge T.scale hm hK hρ hc _ _ _
  exact summable_of_sum_le (fun v => Finset.prod_nonneg fun i _ => hn i (v i))
    (tensor_box hn hs (fun _ => le_rfl))

variable [Nonempty ι]

def modalFactor (T : Tuple ι m) (z : Point) :=
  T.c * T.Q * 8^Fintype.card ι * GraphKernel.majorant T.α z

theorem modal_density_bound (T : Tuple ι m) (G : Grid) (C : ℤ → ℂ) (j : ι → ℕ)
    (x : ℝ) (y : domain T.ε) (v : ι → ℤ) :
    Integrable (modalDensity T G C j x y v) strip ∧
    ∀ z, ‖modalDensity T G C j x y v z‖ ≤ modalCharge T G C j v * modalFactor T z := by
  let k := T.k + jointShift G v
  obtain ⟨i⟩ := ‹Nonempty ι›
  have H := GraphKernel.jet_inputs T.upper T.scale k T.u (fun _ => 0) (h := 0) i
    (Nat.zero_le m) (fun _ _ => T.order)
  refine ⟨(GraphKernel.modeDensity_integrable T.ha T.hb T.hc T.cutoff T.bound
    T.profile H y.property).const_mul _,?_⟩
  intro z
  have h := GraphKernel.modeDensity_bound T.ha T.hb T.hc T.bound T.profile H y.property z
  rw [pow_zero,one_mul] at h
  simp only [modalDensity,norm_mul,GraphKernel.norm_phase,one_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  simp only [jointCoefficient,modalCharge,modalFactor,norm_prod,shiftedCharge,Finset.prod_mul_distrib,
    k,Pi.add_apply,jointShift]
  ring

theorem masked_integral_series (T : Tuple ι m) (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (j : ι → ℕ) (x : ℝ) (y : domain T.ε) :
    let D := maskedDensity T (expansion G C) j x y
    Integrable D strip ∧
    HasSum (fun v => ∫ z, modalDensity T G C j x y v z ∂strip) (∫ z, D z ∂strip) := by
  intro D
  let F := modalDensity T G C j x y
  let W := fun v z => modalCharge T G C j v * modalFactor T z
  have h₀ (v) : AEStronglyMeasurable (F v) strip :=
    (modal_density_bound T G C j x y v).1.aestronglyMeasurable
  have h₁ (v z) : ‖F v z‖ ≤ W v z := (modal_density_bound T G C j x y v).2 z
  have h₂ (z) : Summable (fun v => W v z) :=
    (modal_charge T hm hK hρ hc j).mul_right _
  have h₃ : Integrable (fun z => ∑' v, W v z) strip := by
    simp only [W,tsum_mul_right]
    exact ((GraphKernel.majorant_integrable T.ha T.hb 3).const_mul _).const_mul _
  have h₄ (z) : HasSum (fun v => F v z) (D z) := masked_density_series T hK hρ hc j x y z
  have he : D = (fun z => ∑' v, F v z) := funext fun z => (h₄ z).tsum_eq.symm
  refine ⟨?_,hasSum_integral_of_dominated_convergence W h₀
    (fun v => Eventually.of_forall (h₁ v)) (Eventually.of_forall h₂) h₃
    (Eventually.of_forall h₄)⟩
  rw [he]
  refine h₃.mono' (AEStronglyMeasurable.tsum h₀) (Eventually.of_forall fun z => ?_)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun v => h₁ v z) (h₂ z)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun v => h₁ v z) (h₂ z))

end GsqgSingular.PacketBudget
