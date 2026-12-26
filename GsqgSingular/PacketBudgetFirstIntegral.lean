/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeScale
public import GsqgSingular.Horizontal.LatticeLinear
public import GsqgSingular.CarrierRegular

@[expose] public section

/-!
# Physical observation of the linear graph term

The lattice family of arity one is evaluated on a complex input.
Only its samples on the two bands enter the answer. The proof
uses the integrable joint density before the order sum.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (strip)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 860000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {W : Weights T} {G : Grid} {K : ℝ≥0∞} {ε : ℝ} {m : ℕ}

def firstDensity (D : KernelData ε m) (σ : ℝ) (V : ℝ → ℝ → ℂ) (x y : ℝ) (z : Point) :=
  GraphKernel.coefficient 0 D.α D.c D.χ D.q y z * (V x y - V (x-σ*z.1) (y-z.2))

theorem first_integral (D : KernelData ε m) (hw : ∀ t, W.w t ≤ 1)
    (u : Space G K W (domain ε) m) (t : T) (V : ℝ → ℝ → ℂ)
    (hV : ∀ x (y : domain ε), observe G K W m t x y u = V x y)
    (x : ℝ) (y : domain ε) :
    Integrable (firstDensity D (W.ω t) V x y) strip ∧
      observe G K W m t x y (((graph G W D hw).family 0).operator K (fun _ => u)) =
        ∫ z, firstDensity D (W.ω t) V x y z ∂strip := by
  have hp := D.weight.profile (Nat.zero_le m)
  rw [iteratedDeriv_zero] at hp
  obtain ⟨_,hi,hj,_,hij⟩ := GraphKernel.inversion
    (j := fun _ : Fin 1 => 0) (U := fun _ => spectrum u t)
    D.ha D.hb D.hc D.cutoff D.bound hp (W.ω_pos t).le D.upper
    (fun _ => data u t) 0 (Nat.zero_le m) (fun _ _ => D.order) y.property x
  have he (X Y : ℝ) (hY : Y ∈ domain ε) :
      value 0 (StarProduct.synth G.measure (spectrum u t) X) Y = V X Y := by
    rw [synth_spectrum,Carrier.value_inside _ hY]
    exact hV X ⟨Y,hY⟩
  have hs : GraphKernel.physical G.measure D.α D.c D.χ D.q (W.ω t) x y
      (fun _ : Fin 1 => 0) (fun _ => spectrum u t) = firstDensity D (W.ω t) V x y := by
    funext z
    simp only [GraphKernel.physical,firstDensity,Fintype.card_fin,Nat.sub_self,Fin.prod_univ_one]
    by_cases hz : y.val - z.2 ∈ domain ε
    · rw [he _ _ y.property,he _ _ hz]
    · simp [GraphKernel.coefficient,hp.support _ hz]
  rw [hs] at hj hij
  refine ⟨hj,Eq.trans ?_ hij⟩
  let F := graph G W D hw
  have hh := (coordCLM (domain ε) m 0 y).hasSum
    ((F.family 0).synthesis (K := K) (fun _ => u) x t)
  simp only [map_smul,smul_eq_mul,coordCLM_apply] at hh
  refine hh.unique ((G.tuples hi).congr_fun ?_)
  intro k
  simp only [GraphKernel.spectral,spectrum_freq,Grid.freq_sum,phase]
  exact congrArg (GraphKernel.phase _ * ·)
    ((D.tuple (W.ω_pos t).le (fun i => G.freq (k i))
      (fun i => coeff u (k i) t)).output_apply y)

end GsqgSingular.PacketBudget
