module

public import GsqgSingular.PropagatorKernelGraph
public import GsqgSingular.PropagatorProduct

@[expose] public section

/-! # Uniform singular graph estimate on the closed vertical jet space

The same constant works for all horizontal frequencies, both signs,
all 0 < δ ≤ 1 and every derivative through order M. At order zero
the lower term is the energy of the unweighted graph variable.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet
open GraphKernel (ProfileJet blockIntegral tau)
open scoped Real

variable {ε α Q δ : ℝ} {φ : ℝ → ℝ} {M j : ℕ}

def lowerNorm (φ : ℝ → ℝ) (u : Jet (domain ε) M) (j : ℕ) :=
  if j = 0 then tau (signedProfile φ) (value 0 u)
  else ∑ i ∈ Finset.range j, ‖component _ M i u‖

theorem lowerNorm_nonneg (φ : ℝ → ℝ) (u : Jet (domain ε) M) (j : ℕ) :
    0 ≤ lowerNorm φ u j := by
  unfold lowerNorm
  split
  · exact Real.sqrt_nonneg _
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _

def cutConstant (M : ℕ) (α Q : ℝ) :=
  2 * Band.d (α-1) / (2-α) * (2^M * Q) + 2 * Band.d (α-1) * (√2 + 2 * (2^M * Q))

theorem cutConstant_pos (M : ℕ) (ha : 1 < α) (ha' : α < 2) (hQ : 0 ≤ Q) :
    0 < cutConstant M α Q := by
  have hd := Band.d_pos (q := α-1) ⟨by linarith,by linarith⟩
  have hb := sub_pos.mpr ha'
  unfold cutConstant
  positivity

private theorem split_cut {a b m x y J T L F : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hL : T ≤ L)
    (hF : F ≤ (√2 + 2*m)*L) :
    a*x*(m*(T+J)) + b*y*F ≤ (a*m + b*(√2 + 2*m)) * (x*J+y*L) := by
  have hy := hx.trans hxy
  rw [add_mul]
  apply add_le_add
  · calc
      _ = a*m*(x*J+x*T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul hxy hL hT hy)) (mul_nonneg ha hm)
  · calc
      _ ≤ b*y*((√2+2*m)*L) := mul_le_mul_of_nonneg_left hF (mul_nonneg hb hy)
      _ = b*(√2+2*m)*(y*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hx hJ))
        (by positivity)

theorem signed_cut (ha : 1 < α) (ha' : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hp : ProfileJet ε M (signedProfile φ) Q)
    (k : ℝ) (u : Jet (domain ε) M) (hδ : δ ∈ Ioc 0 1) (hj : j ≤ M)
    {y : ℝ} (hy : y ∈ domain ε) :
    let β := 2-α
    ‖iteratedDerivWithin j
      (fun z => blockIntegral α k z (profileProduct (signedProfile φ) u)) (domain ε) y‖ ≤
      cutConstant M α Q * (δ^β * ‖component _ M j u‖ + δ^(β-1)*lowerNorm φ u j) := by
  intro β
  have he := block_jet_cut ha ha' k (profileProduct_regular hp h₀ hε u).1
    (profileProduct_bound hp h₀ hε u) (profileProduct_support hp u) h₀ hε
    (profileProduct_integrable hp h₀ hε u) (signedProduct_L1 h u) hδ hj hy
  refine he.trans ?_
  have hQ := (hp.profile (Nat.zero_le M)).nonneg
  have hd := Band.d_pos (q := α-1) ⟨by linarith,by linarith⟩
  have hb : 0 < β := sub_pos.mpr ha'
  have hm : 0 ≤ 2^M * Q := by positivity
  have ht : 0 ≤ ∑ i ∈ Finset.range j, ‖component _ M i u‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hl : (∑ i ∈ Finset.range j, ‖component _ M i u‖) ≤ lowerNorm φ u j := by
    cases j with
    | zero => simpa using lowerNorm_nonneg φ u 0
    | succ j => simp [lowerNorm]
  rw [rowBound,Finset.sum_range_succ]
  refine split_cut (div_nonneg (by positivity) hb.le) (by positivity) hm
    (Real.rpow_nonneg hδ.1.le _) (Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2
      (sub_le_self β zero_le_one)) (norm_nonneg _) ht hl ?_
  cases j with
  | zero =>
    simp only [↓reduceIte,lowerNorm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.sqrt_nonneg _)
  | succ j =>
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,rowBound,lowerNorm]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) ht

/-- The actual vertical jet of the integral part of the generator. -/
def kernelJet (ha : 1 < α) (ha' : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (k : ℝ) (u : Jet (domain ε) M) : Jet (domain ε) M :=
  ofContDiffOn _ M (domain_geometry h₀ hε).2
    (fun y => blockIntegral α k y (profileProduct (signedProfile φ) u)) (by
      obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet h M
      exact block_regular ha ha' k (profileProduct_regular hQ h₀ hε u).1
        (profileProduct_bound hQ h₀ hε u) (profileProduct_support hQ u) hε)

theorem kernelJet_apply (ha : 1 < α) (ha' : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (k : ℝ) (u : Jet (domain ε) M) (y : domain ε) :
    coord _ M 0 (kernelJet ha ha' h h₀ hε k u) y =
      blockIntegral α k y (profileProduct (signedProfile φ) u) := by
  rw [kernelJet,coord_ofContDiffOn,Fin.val_zero,iteratedDerivWithin_zero]

/-- Ev:cut with the outer supremum and all quantifiers. -/
theorem ev_cut (ha : 1 < α) (ha' : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (M : ℕ) :
    ∃ C > 0, ∀ (k : ℝ) (u : Jet (domain ε) M) (δ : ℝ), δ ∈ Ioc 0 1 → ∀ j ≤ M,
      ‖component _ M j (kernelJet ha ha' h h₀ hε k u)‖ ≤
        C * (δ^(2-α)*‖component _ M j u‖ + δ^(2-α-1)*lowerNorm φ u j) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet h M
  have hc := cutConstant_pos M ha ha' (hQ.profile (Nat.zero_le M)).nonneg
  refine ⟨_,hc,?_⟩
  intro k u δ hδ j hj
  have hδ' := hδ.1
  have hl := lowerNorm_nonneg φ u j
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
  rw [component_eq _ _ hj,kernelJet,coord_ofContDiffOn]
  simpa only [component_eq _ _ hj] using signed_cut ha ha' h h₀ hε hQ k u hδ hj y.property

end GsqgSingular.Propagator
