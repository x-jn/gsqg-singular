/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartTuple

@[expose] public section

/-!
# Summation and moving-to-frozen comparison on the two closed intervals
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open GraphKernel

variable {P : Moving} {G : Grid} {K ε Δ B b L A M η d : ℝ} {m p : ℕ} {U : Set ℝ}
    (S T : P.Stretch) (D : KernelData ε m) (hK : 0 ≤ K)
    (Z : ℕ → P.Paths G K (domain ε) m)

def inScale (S : P.Stretch) (U : Set ℝ) (L : ℝ) :=
  1 ≤ L ∧ (∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L) ∧
    (∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)

theorem always_inScale (U : Set ℝ) : inScale S U S.maxScale :=
  ⟨S.large, fun t _ => S.upper t, fun t _ => S.lower t⟩

def kernelCost (U : Set ℝ) (p : ℕ) (A L C a : ℝ) (Z : ℕ → P.Paths G K (domain ε) m) :=
  orderCost m L C a (shellMass U p A Z) * majorCost m

variable (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B) (ha : B * log 2 ≤ A)

include hb hB ha

theorem extracted_summable (hi : inScale S P.I M) (hj : inScale S P.J L)
    (h₁ : 8 * (M^m * P.re * shellMass P.I p A Z) ≤ 1/2)
    (h₂ : 8 * (L^m * P.r₀ * shellMass P.J p A Z) ≤ 1/2) :
    Summable (extractedTerm S D hK Z Δ p) :=
  (sum_arity
    ((Window.early P).term_bound S D hK Z hb hB ha hi.1 hi.2.1 hi.2.2 h₁)
    ((Window.late P).term_bound S D hK Z hb hB ha hj.1 hj.2.1 hj.2.2 h₂)).of_norm


theorem extracted_cost {R : ℝ} (c : Window P U R)
    (hl : inScale S U L) (hs : 8 * (L^m * R * shellMass U p A Z) ≤ 1/2)
    (hv : Summable (extractedTerm S D hK Z Δ p)) :
    P.sliceMass U (extracted S D hK Z Δ p) ≤ R * kernelCost U p A L D.cost 8 Z := by
  rw [kernelCost, ← mul_assoc]
  exact slice_arity c.toClip hv.hasSum
    (c.term_bound S D hK Z hb hB ha hl.1 hl.2.1 hl.2.2 hs)

theorem extracted_cut {R : ℝ} (c : Window P U R)
    (hl : inScale S U L) (hs : 8 * (L^m * R * shellMass U p A Z) ≤ 1/2)
    (hr : 0 < d) (h₁ : ∀ r, |r| ≤ d → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    (hv : Summable (extractedTerm S D hK Z Δ p))
    (hf : Summable (extractedTerm S D.full hK Z Δ p)) :
    P.sliceMass U (extracted S D hK Z Δ p - extracted S D.full hK Z Δ p) ≤
      R * kernelCost U p A L (D.cutoffCost d) 8 Z := by
  rw [kernelCost, ← mul_assoc]
  exact slice_arity c.toClip (hv.hasSum.sub hf.hasSum)
    (c.cut_bound S D hK Z hb hB ha hl.1 hl.2.1 hl.2.2 hr h₁ hχ hs)


theorem extracted_scale {R : ℝ} (c : Window P U R)
    (hl : inScale S U L) (hs : 32 * (L^m * R * shellMass U p A Z) ≤ 1/2)
    (hχ : LogCutoff D.χ M) (hη : 0 ≤ η)
    (hr : ∀ t : P.Time, (t:ℝ) ∈ U → T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ U → |T.lam t - S.lam t| ≤ η * S.lam t)
    (hv : Summable (extractedTerm S D hK Z Δ p))
    (hf : Summable (extractedTerm T D hK Z Δ p)) :
    P.sliceMass U (extracted S D hK Z Δ p - extracted T D hK Z Δ p) ≤
      R * kernelCost U p A L (D.cost * (2*(5+M)*η)) 32 Z := by
  rw [kernelCost, ← mul_assoc]
  exact slice_arity c.toClip (hv.hasSum.sub hf.hasSum)
    (c.scale_bound S T D hK Z hb hB ha hl.1 hl.2.1 hl.2.2 hχ hη hr hd hs)

omit hb hB ha in
theorem clock_difference {E : Set ℝ} [CompactSpace E]
    (β : C(P.Time,ℂ)) (u : P.Paths G K E m) :
    (clock G (ENNReal.ofReal K) P.W E m (β - 1)).map u =
      (clock G (ENNReal.ofReal K) P.W E m β).map u - u := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [coeff_sub,sub_apply,clock_coeff,clock_coeff,sub_apply,
    one_apply,sub_smul,one_smul]


omit hb hB ha in
theorem slice_change {E : Set ℝ} [CompactSpace E] (c : Clip P U)
    (β : C(P.Time,ℂ)) (hη : 0 ≤ η) (hβ : ∀ t : P.Time, (t:ℝ) ∈ U → ‖β t - 1‖ ≤ η)
    {u z v : P.Paths G K E m} {a d e R : ℝ}
    (hu : P.sliceMass U (u-z) ≤ R * a) (hz : P.sliceMass U (z-v) ≤ R * d)
    (hv : P.sliceMass U v ≤ R * e) :
    P.sliceMass U (u - (clock G (ENNReal.ofReal K) P.W E m β).map v) ≤
      R * (a + d + η * e) := by
  have h := (c.slice_clock (β-1) hη hβ v).trans (mul_le_mul_of_nonneg_left hv hη)
  have h₁ : P.sliceMass U (u-v) ≤ R*a + R*d := by
    rw [show u-v = (u-z)+(z-v) from by abel]
    simp only [← c.exact_norm, Clip.apply, map_add] at hu hz ⊢
    exact (norm_add_le _ _).trans (add_le_add hu hz)
  rw [show u - (clock G (ENNReal.ofReal K) P.W E m β).map v =
    (u-v) - (clock G (ENNReal.ofReal K) P.W E m (β-1)).map v from by
      rw [clock_difference]; abel]
  exact (c.slice_sub ..).trans ((add_le_add h₁ h).trans_eq (by ring))


theorem kernel_early (β : C(P.Time,ℂ)) (hβ : ∀ t : P.Time, (t:ℝ) ∈ P.I → ‖β t‖ ≤ η)
    (hη : 0 ≤ η) (hi : inScale S P.I M) (hi' : inScale T P.I M)
    (hs : 8 * (M^m * P.re * shellMass P.I p A Z) ≤ 1/2)
    (hv : Summable (extractedTerm S D hK Z Δ p))
    (hf : Summable (extractedTerm T D.full hK Z Δ p)) :
    P.sliceMass P.I (extracted S D hK Z Δ p -
      (clock G (ENNReal.ofReal K) P.W (domain ε) m β).map (extracted T D.full hK Z Δ p)) ≤
      P.re * (kernelCost P.I p A M D.cost 8 Z + η * kernelCost P.I p A M D.full.cost 8 Z) := by
  have h₁ := extracted_cost S D hK Z hb hB ha (Window.early P) hi hs hv
  have h₂ := extracted_cost T D.full hK Z hb hB ha (Window.early P) hi' hs hf
  have h₃ := ((Clip.early P).slice_clock β hη hβ _).trans (mul_le_mul_of_nonneg_left h₂ hη)
  exact ((Clip.early P).slice_sub ..).trans ((add_le_add h₁ h₃).trans_eq (by ring))

theorem kernel_late (β : C(P.Time,ℂ)) (hβ : ∀ t : P.Time, (t:ℝ) ∈ P.J → ‖β t - 1‖ ≤ η)
    (hη : 0 ≤ η) (hj : inScale S P.J L) (hj' : inScale T P.J L)
    (hs : 32 * (L^m * P.r₀ * shellMass P.J p A Z) ≤ 1/2)
    (h₀ : 0 < d) (h₁ : ∀ r, |r| ≤ d → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    (hr : ∀ t : P.Time, (t:ℝ) ∈ P.J → T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ P.J → |T.lam t - S.lam t| ≤ η * S.lam t)
    (hv : Summable (extractedTerm S D hK Z Δ p))
    (hw : Summable (extractedTerm S D.full hK Z Δ p))
    (hf : Summable (extractedTerm T D.full hK Z Δ p)) :
    P.sliceMass P.J (extracted S D hK Z Δ p -
      (clock G (ENNReal.ofReal K) P.W (domain ε) m β).map (extracted T D.full hK Z Δ p)) ≤
      P.r₀ * (kernelCost P.J p A L (D.cutoffCost d) 8 Z +
        kernelCost P.J p A L (D.full.cost * (2*(5+0)*η)) 32 Z +
        η * kernelCost P.J p A L D.full.cost 8 Z) := by
  have hs' : 8 * (L^m * P.r₀ * shellMass P.J p A Z) ≤ 1/2 := by linarith
  exact slice_change (Clip.late P) β hη hβ
    (extracted_cut S D hK Z hb hB ha (Window.late P) hj hs' h₀ h₁ hχ hv hw)
    (extracted_scale S T D.full hK Z hb hB ha (Window.late P) hj hs
      LogCutoff.full hη hr hd hw hf)
    (extracted_cost T D.full hK Z hb hB ha (Window.late P) hj' hs' hf)

end GsqgSingular.LateStart
