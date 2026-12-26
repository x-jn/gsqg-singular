/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphTags

@[expose] public section

/-!
# The free slot in every output seminorm
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Capped (convolutionMajor fiberSum)

variable (p : Scale) {G : Grid} {ε : ℝ} {M n : ℕ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet (domain ε) M →L[ℝ] H)
    {C d : ℝ}
    (hc : 0 ≤ C) (hι : Dominated ι C)
    (hτ : ∀ x, GraphKernel.tau D.q (value 0 x) = Real.sqrt 2 * ‖ι x‖)
    {w : p.Layer G ε M} {v : p.Layer G ε (2*M+1)}
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (h : p.higher w v)
    (z : p.Layer G ε M) (i : Fin (n+2))

def slotCost (D : Family ε M) (n : ℕ) :=
  ((n:ℝ)+3)^M * Capped.Strong.kernelCost D.toKernelData (n+2)

theorem slotCost_nonneg (D : Family ε M) (n : ℕ) : 0 ≤ slotCost D n :=
  mul_nonneg (by positivity) (Capped.Strong.kernelCost_nonneg _ _)

theorem slotCost_ge (D : Family ε M) (n : ℕ) :
    Capped.Strong.kernelCost D.toKernelData (n+2) ≤ slotCost D n :=
  le_mul_of_one_le_left (Capped.Strong.kernelCost_nonneg _ _)
    (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]))

def bucket (D : Family ε M) (v : p.Layer G ε (2*M+1))
    (z : p.Layer G ε M) (i : Fin (n+2)) :=
  fiberSum (convolutionMajor (slotCost D n) (tagged i (p.item ι z) (p.highPrice v)))

theorem bucket_nonneg (D : Family ε M) (v : p.Layer G ε (2*M+1))
    (z : p.Layer G ε M) (i : Fin (n+2)) (j : ℤ) : 0 ≤ p.bucket ι D v z i j :=
  tsum_nonneg fun _ => mul_nonneg (slotCost_nonneg _ _) (Finset.prod_nonneg fun _ _ =>
    tagged_nonneg i (p.item_nonneg ι z) (p.highPrice_nonneg v) _ _)

include hc hι in
theorem bucket_sum (D : Family ε M) (v : p.Layer G ε (2*M+1))
    (z : p.Layer G ε M) (i : Fin (n+2)) :
    HasSum (p.bucket ι D v z i)
      (slotCost D n * (p.mass ι z * (p.highFactor M * ‖v‖)^(n+1))) :=
  tagged_sum i (slotCost D n) (p.hasSum ι hc hι z) (p.highPrice_sum v)

include hc hι hτ hε hε' h in
theorem weighted_energy (j : ℤ) :
    p.free ι (p.term R w z i) j ≤
      fiberSum (convolutionMajor (Capped.Strong.kernelCost D.toKernelData (n+2))
        (tagged i (p.free ι z) (p.highPrice v))) j := by
  let X := p.stack hε hε' h z i
  have hp : X.Controls (X.energy D.toKernelData) (tagged i (p.free ι z) (p.highPrice v)) := by
    refine p.stack_controls hε hε' h z i ((p.energy_sum ι hc hι z).1.mul_left p.r)
      (p.free_nonneg ι z) ?_
    intro k t
    change p.W.factor (G.freq k) t * (P 1 (G.freq k)^M *
      GraphKernel.tau D.q (value 0 (Capped.coeff ((p.stack hε hε' h z i).x i) k t))) ≤ _
    rw [p.stack_at]
    exact p.energy_input ι hτ z k t
  apply p.energy_output ι hτ
  intro t
  have ht := (X.weighted D.toKernelData hp).pointwise j t
  dsimp only [X] at ht
  rw [p.factor_top,p.stack_output R hε hε' h z i,Fintype.card_fin] at ht
  exact ht

include hc hι hτ hε hε' h in
theorem energy_bucket (hd : 0 ≤ d) (hg : p.Gain G n (p.highPrice v) d) (j : ℤ) :
    energyRate p.L (G.freq j) * p.energy ι (G.freq j) (p.mode (p.term R w z i) j) ≤
      d * p.bucket ι D v z i j := by
  refine le_of_mul_le_mul_left ?_ p.amplitude
  rw [mul_left_comm p.r,← mul_assoc p.r d]
  refine (mul_le_mul_of_nonneg_left (p.weighted_energy R ι hc hι hτ hε hε' h z i j)
    (rate_nonneg p.pos _)).trans ?_
  refine tagged_transfer i (t := fun j => energyRate p.L (G.freq j))
    (Capped.Strong.kernelCost_nonneg _ _) (slotCost_ge D n) (mul_nonneg p.amplitude.le hd)
    ((p.energy_sum ι hc hι z).1.mul_left p.r) (p.hasSum ι hc hι z).summable
    (p.highPrice_sum v).summable (p.item_nonneg _ _) (p.highPrice_nonneg _) ?_ j
  intro k hk
  refine (mul_le_mul_of_nonneg_right (hg i k hk) (p.free_nonneg ι z (k i))).trans ?_
  rw [mul_assoc,mul_comm p.r d,mul_assoc d]
  exact mul_le_mul_of_nonneg_left (p.free_discount ι z _) hd

def coordCost (D : Family ε M) (n r : ℕ) :=
  ((n:ℝ)+3)^r * Capped.Strong.kernelCost D.toKernelData (n+2)

theorem coordCost_bounds (D : Family ε M) (n : ℕ) (r : Fin (M+1)) :
    0 ≤ coordCost D n r.val ∧ coordCost D n r.val ≤ slotCost D n :=
  ⟨mul_nonneg (by positivity) (Capped.Strong.kernelCost_nonneg _ _),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (Nat.lt_succ_iff.mp r.isLt))
      (Capped.Strong.kernelCost_nonneg _ _)⟩

include hc hι hε hε' h in
theorem weighted_jet (j : ℤ) (r : Fin (M+1)) :
    p.width r.val * p.jet (G.freq j) (p.mode (p.term R w z i) j) r.val ≤
      fiberSum (convolutionMajor (coordCost D n r.val)
        (tagged i (fun j => p.width r.val * p.item ι z j) (p.highPrice v))) j := by
  let X := p.stack hε hε' h z i
  have hp : X.Controls (X.partialInput r)
      (tagged i (fun j => p.width r.val * p.item ι z j) (p.highPrice v)) := by
    refine p.stack_controls hε hε' h z i ((p.hasSum ι hc hι z).summable.mul_left _)
      (fun j => mul_nonneg (p.width_pos _).le (p.item_nonneg ι z j)) ?_
    intro k t
    change p.W.factor (G.freq k) t * GraphKernel.partialCost (G.freq k)
      (Capped.coeff ((p.stack hε hε' h z i).x i) k t) r.val ≤ _
    rw [p.stack_at]
    exact p.partial_input ι z k t r
  apply p.jet_output
  intro t
  have ht := (X.coordinate D.toKernelData r hp).pointwise j t
  dsimp only [X] at ht
  rw [p.factor_top,p.stack_output R hε hε' h z i,Fintype.card_fin,
    show ((↑(n+2 : ℕ) : ℝ) + 1) = ↑n + 3 by push_cast; ring] at ht
  exact ht

include hc hι hε hε' h in
theorem jet_bucket (j : ℤ) {r : ℕ} (hr : r ≤ M) :
    p.jet (G.freq j) (p.mode (p.term R w z i) j) r ≤ p.bucket ι D v z i j := by
  let s : Fin (M+1) := ⟨r,Nat.lt_succ_of_le hr⟩
  refine le_of_mul_le_mul_left ?_ (p.width_pos r)
  refine (p.weighted_jet R ι hc hι hε hε' h z i j s).trans ?_
  have hh := coordCost_bounds D n s
  have ht := tagged_transfer i (t := fun _ => 1) hh.1 hh.2 (p.width_pos r).le
    ((p.hasSum ι hc hι z).summable.mul_left (p.width r)) (p.hasSum ι hc hι z).summable
    (p.highPrice_sum v).summable (p.item_nonneg _ _) (p.highPrice_nonneg _)
    (fun _ _ => (one_mul _).le) j
  rw [one_mul] at ht
  exact ht

end GsqgSingular.FirstGraph.Scale
