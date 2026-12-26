/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeGraph
public import GsqgSingular.Horizontal.LatticeObservable
public import GsqgSingular.Horizontal.LatticeTau
public import GsqgSingular.GraphKernelStrong

@[expose] public section

/-!
# A fixed free slot for the total-order graph estimate

The higher jets on the other slots may depend on frequency and time.
The bounds use only derivatives through r of the free input for the
rth vertical derivative of the output. At order zero one may instead
use the profile-weighted L² norms on the same free slot and output.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T} {ε : ℝ} {m : ℕ}

/-- No extra derivative is required in the distinguished slot i. -/
structure Strong (G : Grid) (K : ℝ≥0∞) (U : ι → Weights T) (W : Weights T)
    (ε : ℝ) (m : ℕ) where
  i : ι
  x : ∀ l, Space G K (U l) (domain ε) m
  v : ι → ℤ → T → Jet (domain ε) (m+1)
  inclusion : ∀ l, l ≠ i → ∀ j t, coeff (x l) j t =
    derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (v l j t)
  scale : ∀ t i, W.ω t ≤ (U i).ω t
  radius : ∀ t i, W.ρ t ≤ (U i).ρ t
  time : ∀ t, (∏ i, (U i).w t) ≤ W.w t

namespace Strong
variable [DecidableEq ι] (X : Strong G K U W ε m) (D : KernelData ε m)

def cost (f : ℤ → T → ℝ) (l : ι) (j : ℤ) (t : T) :=
  if l = X.i then f j t else GraphKernel.high (W.ω t) (G.freq j) (X.v l j t)

theorem cost_nonneg {f : ℤ → T → ℝ} (h : ∀ j t, 0 ≤ f j t) (l j t) :
    0 ≤ X.cost f l j t := by
  unfold cost
  split
  · exact h j t
  · exact high_nonneg (W.ω_pos t).le _ _

theorem prod_cost (f : ℤ → T → ℝ) (k : ι → ℤ) (t : T) :
    (∏ l, X.cost f l (k l) t) =
      f (k X.i) t * ∏ l ∈ Finset.univ.erase X.i,
        GraphKernel.high (W.ω t) (G.freq (k l)) (X.v l (k l) t) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ X.i)]
  refine congrArg₂ (· * ·) (by simp [cost]) (Finset.prod_congr rfl ?_)
  intro l hl
  exact ite_eq_right (Finset.mem_erase.mp hl).1

/-- g majorizes the specified input norms, with the supremum in time
taken at each frequency. -/
structure Controls (f : ℤ → T → ℝ) (g : ι → ℤ → ℝ) : Prop where
  summable : ∀ l, Summable (g l)
  nonneg : ∀ l j, 0 ≤ g l j
  bound : ∀ l j t, (atFreq (U l) K (G.freq j)).factor (G.freq j) t * X.cost f l j t ≤ g l j

def kernelCost (n : ℕ) := D.c*D.Q*8^n * ∫ z, majorant D.α z ∂strip

theorem kernelCost_nonneg (n : ℕ) : 0 ≤ kernelCost D n := by
  have hc := D.hc
  have hq := (D.weight.profile (Nat.zero_le m)).nonneg
  exact mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg _))

def partialInput (r : Fin (m+1)) (j : ℤ) (t : T) :=
  partialCost (G.freq j) (coeff (X.x X.i) j t) r.val

def energy (j : ℤ) (t : T) :=
  P 1 (G.freq j)^m * tau D.q (value 0 (coeff (X.x X.i) j t))

def tuple (k : ι → ℤ) (t : T) :=
  D.tuple (W.ω_pos t).le (fun i => G.freq (k i)) (fun i => coeff (X.x i) (k i) t)

omit [DecidableEq ι] in
theorem extra (k : ι → ℤ) (t : T) :
    (X.tuple D k t).Extra X.i (fun l => X.v l (k l) t) :=
  (X.tuple D k t).extra_of_inclusion _ _ fun l hl => X.inclusion l hl _ _

theorem profile : Profile (domain ε) D.q D.Q := by
  simpa using D.weight.profile (Nat.zero_le m)

variable [Nonempty ι] [FirstCountableTopology T]

def family : Family G U W (domain ε) m :=
  graphFamily G W D X.scale X.radius X.time

def output := (X.family D).operator K X.x

/-- The fixed free slot gives a bound by the convolution of the partial
jet norm on that slot and the strong majorants on all other slots. -/
theorem coordinate (r : Fin (m+1)) {g : ι → ℤ → ℝ} (h : X.Controls (X.partialInput r) g) :
    let B := (Fintype.card ι + 1 : ℝ)^r.val * kernelCost D (Fintype.card ι)
    Majorized (fun j t => (atFreq W K (G.freq j)).factor (G.freq j) t *
      P 1 (G.freq j)^(m-r.val) * ‖coord (domain ε) m r (coeff (X.output D) j t)‖)
      (convolutionMajor B g) (B * ∏ i, ∑' j, g i j) := by
  intro B
  refine (X.family D).observed_product X.x (coord _ _ r) (fun k => P 1 k^(m-r.val))
    (fun _ => pow_nonneg (P_nonneg zero_le_one _) _) h.summable h.nonneg
    (mul_nonneg (by positivity) (kernelCost_nonneg D _)) _
    (X.cost_nonneg (fun _ _ => partialCost_nonneg _ _ _)) h.bound ?_
  intro k t
  rw [X.prod_cost]
  unfold B
  rw [mul_assoc]
  exact (X.tuple D k t).strong_coord X.i _ (X.extra D k t) r

/-- At vertical order zero the input and output can both be measured
by the exact weighted L² norm τ of the graph problem. -/
theorem weighted {g : ι → ℤ → ℝ} (h : X.Controls (X.energy D) g) :
    let B := kernelCost D (Fintype.card ι)
    Majorized (fun j t => (atFreq W K (G.freq j)).factor (G.freq j) t *
      P 1 (G.freq j)^m * tau D.q (value 0 (coeff (X.output D) j t)))
      (convolutionMajor B g) (B * ∏ i, ∑' j, g i j) := by
  intro B
  have hu (j t) : 0 ≤ X.energy D j t :=
    mul_nonneg (pow_nonneg (P_nonneg zero_le_one _) _) (Real.sqrt_nonneg _)
  have hb (k : ι → ℤ) (t : T) :
      P 1 (∑ l, G.freq (k l))^m *
        ‖tauMap (profile D) m ((X.family D).symbol k (paths X.x k) t)‖ ≤
      B * ∏ i, X.cost (X.energy D) i (k i) t := by
    have he (y : domain ε) :
        component (domain ε) m 0 ((X.family D).symbol k (paths X.x k) t) y =
        (X.tuple D k t).base y := by
      rw [component_eq _ _ (Nat.zero_le _)]
      exact (X.tuple D k t).output_apply y
    rw [tauMap_norm_rep _ _ _ he, X.prod_cost]
    exact (X.tuple D k t).strong_tau X.i _ (X.extra D k t)
  have hout := (X.family D).observed_product X.x (tauMap (profile D) m) (fun k => P 1 k^m)
    (fun _ => pow_nonneg (P_nonneg zero_le_one _) _) h.summable h.nonneg
    (kernelCost_nonneg D _) _ (X.cost_nonneg hu) h.bound hb
  simp only [tauMap_norm] at hout
  exact hout

end Strong
end GsqgSingular.Horizontal.Capped
