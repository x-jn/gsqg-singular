/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentForm

@[expose] public section

/-!
# Concrete test directions on the transported support

Only forward growth for the admissible matrices enters. The vertical
one-form is the derivative of the actual initial label.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open OldFlow (Selected CommonGrowth normE)
open MovingFrame (Mat traceless)

variable {T w R h η M : ℝ} {U : Velocity} {D : ℝ → Set Mat}
variable {S : Set Point} {g : ℝ → ℝ}

def directions (u : Regular T U) (D : ℝ → Set Mat) (g : ℝ → ℝ) (w R h t : ℝ) :=
  test (polar D T g w R t) h (label u w t)

theorem sampled (u : Regular T U)
    (hs : ∀ q : Icc 0 T, ∀ x ∈ transported u S q,
      fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x))
    (q : Icc 0 T) {x : Point} (hx : x ∈ transported u S q) :
    Selected D 0 T (pathMatrix u q x) ∧
      ∀ p : Icc 0 T, traceless (pathMatrix u q x p) := by
  have he (p : Icc 0 T) := hs p _ ((transported_flow u S q p x).mpr hx)
  exact ⟨Eventually.of_forall fun r hr => (he ⟨r,hr⟩).1, fun p => (he p).2⟩

theorem variation_polar (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hc : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r)
    (hs : ∀ q : Icc 0 T, ∀ x ∈ transported u S q,
      fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x))
    (q p : Icc 0 T) (hpq : p ≤ q) {x : Point} (hx : x ∈ transported u S q)
    {v : Point} (hv : v ∈ polar D T g w R q) :
    fderiv ℝ (flow u q p) x v ∈ polar D T g w R p := by
  obtain ⟨h₁,h₂⟩ := sampled u hs q hx
  have hsub : Icc p.val q.val ⊆ Icc 0 T := Icc_subset_Icc p.property.1 q.property.2
  have hi : IntervalIntegrable (pathMatrix u q x) volume p q :=
    ((pathMatrix_cont u q x).mono hsub).intervalIntegrable_of_Icc hpq
  exact polar_transport hc p.property ⟨hpq,q.property.2⟩ hg h₁ hi
    (Eventually.of_forall (fun r hr => h₂ ⟨r,hsub hr⟩))
    ((variation_path u hu q x v).restrict p.property q.property) (by
      rw [variation_self]; exact hv)

theorem directions_transport (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hc : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r)
    (hs : ∀ q : Icc 0 T, ∀ x ∈ transported u S q,
      fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x))
    (q p : Icc 0 T) (hpq : p ≤ q) {x : Point} (hx : x ∈ transported u S q)
    {v : Point} (hv : v ∈ directions u D g w R h q x) :
    fderiv ℝ (flow u q p) x v ∈ directions u D g w R h p (flow u q p x) :=
  test_transport (fun _ h' => variation_polar u hu hc hg hs q p hpq hx h')
    (label_pull u hu w q p x) hv

theorem label_size (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hc : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1) (hw : 0 < w) (hR : 0 ≤ R)
    (hs : ∀ q : Icc 0 T, ∀ x ∈ transported u S q,
      fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x))
    (q : Icc 0 T) {x : Point} (hx : x ∈ transported u S q) :
    (w/g q) * PV.radius (dual (label u w q x)) ≤ R := by
  refine dual_bound (div_pos hw (hg _ q.property)) hR ?_
  intro v hv
  have hs' := (sampled u hs q hx).1
  have ht := variation_polar u hu hc hg hs q (start u) q.property.1 hx
    (polar_inner hc q.property hg hw.le hv)
  have h₁ : PV.radius (variation u q x v 0) ≤ R * (w / g 0) :=
    polar_outer ⟨_,hs'⟩ (start u).property (hg _ (start u).property) hw.le hR ht
  rw [hg₀,div_one,mul_comm] at h₁
  rw [label_eval,abs_mul,abs_of_pos (inv_pos.mpr hw),inv_mul_le_iff₀ hw]
  exact (OldFlow.normE_snd _).trans h₁

theorem label_variation (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hc : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1) (hw : 0 < w) (hR : 0 ≤ R)
    (hs : ∀ q : Icc 0 T, ∀ x ∈ transported u S q,
      fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x))
    (q : Icc 0 T) {x y : Point} (hx : x ∈ transported u S q) (hy : y ∈ transported u S q)
    (hM : 0 ≤ M)
    (hm : ∀ s ∈ Icc 0 q.val, ∀ v,
      normE ((pathMatrix u q y s - pathMatrix u q x s) v) ≤ M * normE v) :
    (w/g q) * PV.radius (dual (label u w q x - label u w q y)) ≤ T*(R^2*M) := by
  have hT := u.positive
  refine dual_bound (div_pos hw (hg _ q.property)) (by positivity) ?_
  intro v hv
  obtain ⟨h₁,h₂⟩ := sampled u hs q hx
  obtain ⟨h₃,h₄⟩ := sampled u hs q hy
  have hsub : Icc 0 q.val ⊆ Icc 0 T := Icc_subset_Icc_right q.property.2
  have hi (z : Point) : IntervalIntegrable (pathMatrix u q z) volume 0 q :=
    ((pathMatrix_cont u q z).mono hsub).intervalIntegrable_of_Icc q.property.1
  have hzero : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have h₅ := ordinate_variation hc q.property hg hg₀ hw.le hR h₁ h₃ (hi x) (hi y)
    (Eventually.of_forall fun r hr => h₂ ⟨r,hsub hr⟩)
    (Eventually.of_forall fun r hr => h₄ ⟨r,hsub hr⟩) hM hm
    ((variation_path u hu q x v).restrict hzero q.property)
    ((variation_path u hu q y v).restrict hzero q.property)
    (by rw [variation_self,variation_self]) (by rw [variation_self]; exact hv)
  rw [sub_apply,label_eval,label_eval,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hw),
    inv_mul_le_iff₀ hw]
  exact h₅.trans ((mul_le_mul_of_nonneg_right q.property.2 (by positivity :
    0 ≤ R^2*w*M)).trans_eq (by ring))

theorem directions_parallel (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hc : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1) (hw : 0 < w) (hR : 0 ≤ R)
    (hs : ∀ q : Icc 0 T, ∀ x ∈ transported u S q,
      fderiv ℝ (U q) x ∈ OldFlow.hull (D q) ∧ traceless (fderiv ℝ (U q) x))
    (q : Icc 0 T) (hh : 0 < h) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : T*(R^2*M)*(h*R) ≤ η)
    (hm : ∀ x ∈ transported u S q, ∀ y ∈ transported u S q,
      PV.radius (x-y) ≤ 2*((w/g q)*h) → ∀ s ∈ Icc 0 q.val, ∀ v,
      normE ((pathMatrix u q x s - pathMatrix u q y s) v) ≤ M * normE v) :
    Parallel (transported u S q) (directions u D g w R h q) ((w/g q)*h) η := by
  intro x hx z hz hy v hv
  have hT := u.positive
  have hsel := (sampled u hs q hx).1
  have hdiff := label_variation u hu hc hg hg₀ hw hR hs q hy hx hM
    (hm x hx (x-z) hy (by rwa [sub_sub_cancel]))
  refine test_parallel hh (div_pos hw (hg _ q.property)) (by positivity) hη hsmall
    (fun _ h₁ h₂ _ hv' => polar_contract hw.le hR h₁ h₂ hv') ?_ hdiff hv
  exact fun _ h' => polar_outer ⟨_,hsel⟩ q.property (hg _ q.property) hw.le hR h'

end GsqgSingular.BareTangent
