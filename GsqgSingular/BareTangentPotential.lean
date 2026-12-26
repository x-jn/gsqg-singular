/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentFar

@[expose] public section

/-!
# Gevrey-four bounds for the potential of the truncated physical velocity
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open PV (radius norm_le_radius)

def potentialConstant (α : ℝ) := innerConstant α + 4

variable {α C δ h R A M r ε : ℝ} {O : Point →L[ℝ] Point} {f g : Field}
variable {n m : ℕ} {S : Set Point} {V : Point → Set Point}

theorem potentialConstant_pos (hb : α < 2) : 0 < potentialConstant α :=
  add_pos_of_nonneg_of_pos (innerConstant_nonneg hb) (by norm_num)

theorem jet_add_abs (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : Point) (v : Fin n → Point) :
    |iteratedFDeriv ℝ n (f+g) z v| ≤ |iteratedFDeriv ℝ n f z v| +
      |iteratedFDeriv ℝ n g z v| := by
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt, add_apply]
  exact abs_add_le _ _

theorem jet_sub_abs (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : Point) (v : Fin n → Point) :
    |iteratedFDeriv ℝ n (f-g) z v| ≤ |iteratedFDeriv ℝ n f z v| +
      |iteratedFDeriv ℝ n g z v| := by
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt, sub_apply]
  exact abs_sub _ _

theorem jet_split_abs {a b c e : Field} (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    (z : Point) (v : Fin n → Point) :
    |iteratedFDeriv ℝ n (f + (a-b) - (c-e)) z v| ≤
      |iteratedFDeriv ℝ n f z v| +
      (|iteratedFDeriv ℝ n a z v| + |iteratedFDeriv ℝ n b z v|) +
      (|iteratedFDeriv ℝ n c z v| + |iteratedFDeriv ℝ n e z v|) := by
  refine (jet_sub_abs (f := f + (a-b)) (g := c-e) (hf.add (ha.sub hb))
    (hc.sub he) z v).trans (add_le_add ?_ (jet_sub_abs hc he z v))
  exact (jet_add_abs (g := a-b) hf (ha.sub hb) z v).trans
    (add_le_add le_rfl (jet_sub_abs ha hb z v))

/-- All the regularity needed beyond estimates of f at order zero
enters through the shifted inner convolution. -/
theorem potential_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hM : 0 ≤ M) (hA : C*R ≤ A) (hr : δ*h ≤ r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (hs : tsupport f ⊆ S)
    (he : ExteriorEstimate α C) (hv : ∀ z ∈ S, ∀ u ∈ V z, ‖u‖ ≤ h*R*δ)
    (hε : 0 ≤ ε) (ht : (1+ε)^m ≤ 2) (hp : Parallel S V (δ*h) ε)
    (hF : Bound S V A m f M) :
    PosBound S V A m (potential α δ r O f) (potentialConstant α * h^(2-α) * M) := by
  intro k hk hl z hz v hw
  cases k with
  | zero => omega
  | succ n =>
    have hd := mul_pos hδ hh
    have hr' := hd.trans_le hr
    let u := v (Fin.last n)
    have hu : ‖u‖ ≤ h*R*δ := hv _ hz _ (hw _)
    have hu₁ : |u.1| ≤ h*R*δ := (Real.norm_eq_abs _).symm.le.trans
      ((norm_fst_le u).trans hu)
    have hu₂ : |u.2| ≤ h*R*δ := (Real.norm_eq_abs _).symm.le.trans
      ((norm_snd_le u).trans hu)
    have hw' : ∀ i, ‖Fin.init v i‖ ≤ h*R*δ := fun _ => hv _ hz _ (hw _)
    have hG := hF.global hM hs
    have hshort := inner_bound hb hδ hh hO hf ((mul_nonneg hC.le hR).trans hA)
      hM hε ht hs hp hF _ hl _ hz v hw
    have hreg := (potential_regular δ hb hd hO hf).1
    rw [jet_succ hreg] at hshort
    rw [jet_succ (potential_regular δ hb hr' hO hf).1,
      potential_split ha hb hδ hh hr hO hf]
    have h₁ {b : ℝ} := exterior_term (n := n) (b := b) ha hb hδ hh hR hC hM hA le_rfl hO hf hG he
    have h₂ {b : ℝ} := exterior_term (n := n) (b := b) ha hb hδ hh hR hC hM hA hr hO hf hG he
    refine (jet_split_abs (d_smooth hreg u)
      (extTerm_smooth δ ha hb hd hO hf u.1 true)
      (extTerm_smooth δ ha hb hr' hO hf u.1 true)
      (extTerm_smooth δ ha hb hd hO hf u.2 false)
      (extTerm_smooth δ ha hb hr' hO hf u.2 false) z (Fin.init v)).trans ?_
    refine (add_le_add (add_le_add hshort (add_le_add
      (h₁ hu₁ true z _ hw') (h₂ hu₁ true z _ hw'))) (add_le_add
      (h₁ hu₂ false z _ hw') (h₂ hu₂ false z _ hw'))).trans_eq ?_
    unfold potentialConstant
    ring

end GsqgSingular.BareTangent
