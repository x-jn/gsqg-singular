/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/ExteriorPotential.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldPrimitive
public import GsqgSingular.PreparedOldMixed
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# A compact extension with the Gevrey constants of the old field

The cutoff uses the same Gevrey-two transition as the compact kernel.
The extra vertical factor is identically one near the observation strip.
-/

noncomputable section
open Set MeasureTheory Metric Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.PreparedOld
open Causal.Exterior

namespace Bump
open PV.Convolution.Growth

def shape (x : ℝ) := Real.smoothTransition (7/2 - 2*x) * Real.smoothTransition (7/2 + 2*x)
def exterior (R x : ℝ) := shape (R⁻¹*x)

theorem shape_gevrey : Gevrey univ shape := by
  obtain ⟨_,A,B,hA,hB,h⟩ := smoothTransition_gevrey
  have hk (x : ℝ) (n : ℕ) : |iteratedDeriv n Real.smoothTransition x| ≤ A * B^n * weight n := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using h n x (mem_univ _)
  have hp (c : ℝ) (hc : |c| = 2) :
      Gevrey univ (fun t => Real.smoothTransition (7/2+c*t)) := by
    have hs : ContDiff ℝ ∞ (fun t => Real.smoothTransition (7/2+t)) := by fun_prop
    refine ⟨(show ContDiff ℝ ∞ (fun t => Real.smoothTransition (7/2+c*t)) by
      fun_prop).contDiffOn,A,2*B,hA,by positivity,fun n x _ => ?_⟩
    have hs' : ContDiff ℝ n (fun t => Real.smoothTransition (7/2+t)) := hs.of_le (by simp)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
      iteratedDeriv_comp_const_mul hs' c, iteratedDeriv_comp_const_add,abs_mul,abs_pow,hc]
    exact (mul_le_mul_of_nonneg_left (hk _ n) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  rw [show shape = (fun t => Real.smoothTransition (7/2+(-2)*t)) *
      (fun t => Real.smoothTransition (7/2+2*t)) by
    funext t
    simp [shape,sub_eq_add_neg]]
  exact Gevrey.mul isOpen_univ (hp _ (by norm_num)) (hp _ (by norm_num))

theorem exists_bound : ∃ k : ℝ, 1 ≤ k ∧ ∀ (n : ℕ) (x : ℝ),
    |iteratedDeriv n shape x| ≤ k^(n+1) * (n.factorial : ℝ)^2 := by
  obtain ⟨_,A,B,hA,hB,h⟩ := shape_gevrey
  refine ⟨max 1 (max A B), le_max_left _ _, fun n x => ?_⟩
  have hh := h n x (mem_univ _)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,weight] at hh
  refine hh.trans ?_
  rw [pow_succ' (max 1 (max A B)) n]
  have h₁ : A ≤ max 1 (max A B) := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : B ≤ max 1 (max A B) := (le_max_right _ _).trans (le_max_right _ _)
  gcongr

def K := Classical.choose exists_bound
theorem K_ge : 1 ≤ K := (Classical.choose_spec exists_bound).1
theorem K_pos : 0 < K := zero_lt_one.trans_le K_ge

theorem exterior_properties {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (exterior R) ∧
    (∀ x, exterior R (-x) = exterior R x) ∧
    (∀ x, exterior R x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, |x| ≤ 5/4*R → exterior R x = 1) ∧
    (∀ x, 7/4*R ≤ |x| → exterior R x = 0) ∧
    ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n (exterior R) x| ≤
      K^(n+1) * (n.factorial : ℝ)^2 / R^n := by
  have hs := contDiffOn_univ.mp shape_gevrey.1
  refine ⟨hs.comp (contDiff_const.mul contDiff_id), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [exterior,shape,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    exact mul_comm _ _
  · intro x
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩
  · intro x hx
    have ha : |R⁻¹*x| ≤ 5/4 := by
      rw [abs_mul,abs_inv,abs_of_pos hR,inv_mul_le_iff₀ hR,mul_comm]
      exact hx
    rw [abs_le] at ha
    rw [exterior, shape, Real.smoothTransition.one_of_one_le (show 1 ≤ 7/2-2*(R⁻¹*x) by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 7/2+2*(R⁻¹*x) by linarith), one_mul]
  · intro x hx
    have ha : 7/4 ≤ |R⁻¹*x| := by
      rw [abs_mul,abs_inv,abs_of_pos hR,le_inv_mul_iff₀ hR,mul_comm]
      exact hx
    rcases le_abs.mp ha with h|h
    · rw [exterior, shape, Real.smoothTransition.zero_of_nonpos
        (show 7/2-2*(R⁻¹*x) ≤ 0 by linarith),zero_mul]
    · rw [exterior, shape, Real.smoothTransition.zero_of_nonpos
        (show 7/2+2*(R⁻¹*x) ≤ 0 by linarith),mul_zero]
  · intro n x
    have hs' : ContDiff ℝ n shape := hs.of_le (by simp)
    unfold exterior
    rw [iteratedDeriv_comp_const_mul hs' R⁻¹,abs_mul,abs_pow,abs_inv,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left ((Classical.choose_spec exists_bound).2 n _)
      (by positivity : 0 ≤ (R⁻¹)^n)).trans_eq (by rw [inv_pow,inv_mul_eq_div]; rfl)

end Bump

variable {α D C d R : ℝ} (q : Class α D C d R)
section DerivativeBounds
variable {x y : ℝ}
/-- Absorb the fixed Gevrey constant of the spatial cutoff and the
binomial sum, retaining the total-order factorial. -/
def constant (C : ℝ) : ℝ := 4 * Bump.K * C

theorem const_ge (hC : 1 ≤ C) : 1 ≤ constant C := by
  have hK : 1 ≤ Bump.K := Bump.K_ge
  unfold constant
  nlinarith

theorem horizontal_bound (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R) (hC : 1 ≤ C)
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (Bump.exterior R) x| ≤
      Bump.K * (constant C / 2 / d)^n * (n.factorial : ℝ)^2 := by
  have hk := Bump.K_pos
  have hc := zero_lt_one.trans_le (const_ge hC)
  have h₀ : Bump.K ≤ constant C / 2 := by unfold constant; nlinarith
  refine ((Bump.exterior_properties hR).2.2.2.2.2 n x).trans ?_
  rw [pow_succ,div_pow]
  calc
    _ ≤ ((constant C / 2)^n * Bump.K) * (n.factorial : ℝ)^2 / d^n := by gcongr
    _ = _ := by ring

theorem product_bound (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hx : |x| < 2*R) (hy : |y| < 2*R) (i j : ℕ) :
    |iteratedDeriv i (fun t => Bump.exterior R t * height q j y t) x| ≤
      constant C * (R * D^(-(α-1)/2)) * (constant C/d)^(i+j) *
        ((i+j).factorial : ℝ)^2 := by
  have hρ : ContDiffAt ℝ i (Bump.exterior R) x :=
    ((Bump.exterior_properties hR).1.of_le (by simp)).contDiffAt
  have hp : ContDiffAt ℝ i (height q j y) x := (height_smooth q hR hx hy j).of_le (by simp)
  rw [iteratedDeriv_fun_mul hρ hp]
  have hk := Bump.K_pos
  have hC₀ := zero_lt_one.trans_le hC
  have hK : 1 ≤ Bump.K := Bump.K_ge
  have hc₀ := zero_lt_one.trans_le (const_ge hC)
  have hC₁ : C ≤ constant C / 2 := by unfold constant; nlinarith
  let W := constant C * (R * D^(-(α-1)/2)) * (constant C/2/d)^(i+j) * ((i+j).factorial : ℝ)^2
  have hw : 0 ≤ W := by unfold W; positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.range (i+1), (i.choose n : ℝ) * W := by
      apply Finset.sum_le_sum
      intro n hn
      have hn₁ : n ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hf : (n.factorial : ℝ) * (i-n+j).factorial ≤ (i+j).factorial := by
        rw [show i-n+j = i+j-n by omega]
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (i+j))
          (Nat.factorial_mul_factorial_dvd_factorial (show n ≤ i+j by omega))
      simp only [abs_mul,Nat.abs_cast]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (horizontal_bound hR hd hdR hC n x)
        (Nat.cast_nonneg _)) (primitive_bound_all q hR hd hdR hD hC hx hy (i-n) j)
        (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ (i.choose n : ℝ) *
            (Bump.K*(constant C/2/d)^n*(n.factorial : ℝ)^2) *
            (4*C*(R*D^(-(α-1)/2))*(constant C/2/d)^(i-n+j)*((i-n+j).factorial : ℝ)^2) := by
              gcongr
        _ = (i.choose n : ℝ) * (constant C * (R * D^(-(α-1)/2)) *
            ((constant C/2/d)^n * (constant C/2/d)^(i-n+j)) *
            ((n.factorial : ℝ) * (i-n+j).factorial)^2) := by unfold constant; ring
        _ ≤ _ := by
          rw [← pow_add,show n+(i-n+j) = i+j by omega]
          unfold W
          gcongr
    _ ≤ _ := by
      rw [← Finset.sum_mul,show (∑ n ∈ Finset.range (i+1), (i.choose n : ℝ)) = 2^i from
        by exact_mod_cast Nat.sum_range_choose i]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.le_add_right i j)) hw).trans_eq ?_
      unfold W
      rw [show constant C/d = 2*(constant C/2/d) by ring,mul_pow]
      ring

end DerivativeBounds

section Cutoff

variable {x y : ℝ}

/-- An auxiliary vertical cutoff avoids any choice of smooth extension
of the field outside the domain of the projection. -/
def potential (x : Point) :=
  Bump.exterior R x.1 * Bump.exterior R x.2 * primitive q x

theorem potential_zero (hR : 0 < R) {z : Point}
    (hz : 7/4*R ≤ |z.1| ∨ 7/4*R ≤ |z.2|) : potential q z = 0 := by
  have h := (Bump.exterior_properties hR).2.2.2.2.1
  cases hz with
  | inl h₁ => simp [potential,h _ h₁]
  | inr h₂ => simp [potential,h _ h₂]

theorem potential_vanish (hR : 0 < R) {z : Point}
    (hz : ¬ (|z.1| < 2*R ∧ |z.2| < 2*R)) :
    potential q =ᶠ[𝓝 z] fun _ => 0 := by
  by_cases h : |z.1| < 2*R
  · have h₂ : 7/4*R < |z.2| := by
      have h' : 2*R ≤ |z.2| := le_of_not_gt (fun h₂ => hz ⟨h,h₂⟩)
      linarith
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h₂)] with u hu
    exact potential_zero q hR (Or.inr hu.le)
  · have h₁ : 7/4*R < |z.1| := by linarith
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds h₁)] with u hu
    exact potential_zero q hR (Or.inl hu.le)

theorem potential_smooth (hR : 0 < R) : ContDiff ℝ ∞ (potential q) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : |z.1| < 2*R ∧ |z.2| < 2*R
  · have hc := (Bump.exterior_properties hR).1
    exact (((hc.comp contDiff_fst).mul (hc.comp contDiff_snd)).contDiffAt).mul
      ((primitive_smooth q hR).contDiffAt (box_nhds h.1 h.2))
  · exact contDiffAt_const.congr_of_eventuallyEq (potential_vanish q hR h)

theorem potential_even (hR : 0 < R) (z : Point) : potential q (-z) = potential q z := by
  by_cases h : |z.1| < 2*R ∧ |z.2| < 2*R
  · have hm : z ∈ box R := mem_of_mem_nhds (box_nhds h.1 h.2)
    simp [potential,primitive_even q hR z hm,(Bump.exterior_properties hR).2.1]
  · rw [(potential_vanish q hR (z := z) h).eq_of_nhds]
    exact (potential_vanish q hR (z := -z) (by simpa using h)).eq_of_nhds

theorem height_cutoff (hR : 2 ≤ R) (hy : |y| ≤ 2) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun v => potential q (x,v)) y =
      Bump.exterior R x * height q j y x := by
  have he : (fun v => potential q (x,v)) =ᶠ[𝓝 y]
      (fun v => Bump.exterior R x * primitive q (x,v)) := by
    have h : |y| < 5/4*R := by linarith
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with v hv
    have hr := (Bump.exterior_properties (by linarith : 0 < R)).2.2.2.1 v hv.le
    simp [potential,hr]
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul_field]
  rfl

theorem mixed_cutoff (hR : 2 ≤ R) (hy : |y| ≤ 2) (i j : ℕ) (x : ℝ) :
    mixed i j (potential q) (x,y) =
      iteratedDeriv i (fun t => Bump.exterior R t * height q j y t) x := by
  rw [mixed_slice (potential_smooth q (by linarith))]
  simp_rw [height_cutoff q hR hy]

theorem gevrey (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) :
    Potential (constant C) (R*D^(-(α-1)/2)) d R (potential q) := by
  have hr : 0 < R := by linarith
  refine ⟨potential_smooth q hr,fun x y hx _ => potential_zero q hr (Or.inl ?_),?_⟩
  · change 7/4*R ≤ |x|
    linarith
  intro i j x y hy
  rw [mixed_cutoff q hR hy]
  by_cases hx : |x| < 2*R
  · exact product_bound q hr hd hdR hD hC hx (by linarith) i j
  · have h : 7/4*R < |x| := by linarith
    have he : (fun t => Bump.exterior R t * height q j y t) =ᶠ[𝓝 x]
        (fun _ => (0:ℝ)) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with v hv
      rw [(Bump.exterior_properties hr).2.2.2.2.1 _ hv.le,zero_mul]
    have hc := zero_lt_one.trans_le (const_ge hC)
    rw [he.iteratedDeriv_eq]
    simp
    positivity

theorem central_eq (hR : 2 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ 2) :
    potential q =ᶠ[𝓝 (x,y)] primitive q := by
  have h₁ : |x| < 5/4*R := by linarith
  have h₂ : |y| < 5/4*R := by linarith
  have hr := (Bump.exterior_properties (by linarith : 0 < R)).2.2.2.1
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds h₁),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h₂)] with z h₃ h₄
  simp [potential,hr _ h₃.le,hr _ h₄.le]

theorem recover (hR : 2 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ 2) :
    mixed 1 0 (potential q) (x,y) = (coord q [] (x,y)).2 ∧
    mixed 0 1 (potential q) (x,y) = -(coord q [] (x,y)).1 := by
  have h₁ : |x| < 2*R := by linarith
  have h₂ : |y| < 2*R := by linarith
  have h := (primitive_at q (by linarith) h₁ h₂).congr_of_eventuallyEq (central_eq q hR hx hy)
  simp [mixed,pD, GlobalEnergy.axis,h.fderiv,form]

end Cutoff

theorem jets_continuous (hR : 2 ≤ R) (j : ℕ) (x : ℝ) :
    Continuous (fun p : Class α D C d R => evalJets (potential p) j x) := by
  have hr : 0 < R := by linarith
  have hy : |(0:ℝ)| < 2*R := by simpa using (show 0 < 2*R by positivity)
  change Continuous (fun p : Class α D C d R =>
    Complex.ofReal (iteratedDeriv j (fun v => potential p (x,v)) (0:ℝ)))
  simp_rw [height_cutoff _ hR (by norm_num : |(0:ℝ)| ≤ 2)]
  by_cases hx : |x| < 2*R
  · have hm := mem_of_mem_nhds (box_nhds hx hy)
    have hh : Continuous (fun p : Class α D C d R => height p j 0 x) := by
      cases j with
      | zero =>
        simp_rw [height_zero]
        exact primitive_continuous hr hm
      | succ j =>
        simp_rw [height_pos _ hr hx hy]
        exact (coord_continuous_at (List.replicate j true) hm).fst.neg
    exact (continuous_const.mul hh).ofReal
  · simp only [(Bump.exterior_properties hr).2.2.2.2.1 x (by linarith),zero_mul]
    exact continuous_const

end GsqgSingular.PreparedOld
