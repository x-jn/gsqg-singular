/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyScales
public import GsqgSingular.GlobalEnergyFrame

@[expose] public section

/-!
# Recovery on one common interval

A residual of size exp(−40M) at each time and an initial discrepancy
of the same size give global H⁶ control, strict C⁴ improvement and
pointwise comparison in a rotating frame. Recovery of an exact plateau
is a separate question about the transported scalar.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales UniformDecay FourierDeriv

variable {α a D b β m c δ S : ℝ} {j : ℕ}

theorem large_Q (hb : 40 ≤ b) (j : ℕ) : 40 ≤ Q b j := by
  have hb' : 0 < b := by linarith
  refine le_trans ?_ ((Q_strictMono hb').monotone (Nat.zero_le j))
  rw [Q_zero]
  exact (show (40:ℝ) ≤ b^2 + 1 by nlinarith).trans (Real.add_one_le_exp _)

theorem large_budget (hb : 40 ≤ b) (hm : 2 ≤ m) (j : ℕ) : 256 ≤ Q b j ^ m := by
  have hq := large_Q hb j
  have hh := Real.rpow_le_rpow_of_exponent_le (one_le_Q b j) hm
  rw [Real.rpow_two] at hh
  exact (show 256 ≤ Q b j ^ 2 by nlinarith).trans hh

theorem residual_budget {M E : ℝ} {r : ℝ → ℝ}
    (hS : 0 ≤ S) (h₁ : S ≤ M) (hE : E ≤ Real.exp (-40*M))
    (hc : ContinuousOn r (Icc 0 S)) (hr : ∀ t ∈ Icc 0 S, r t ≤ Real.exp (-40*M)) :
    E + (∫ t in (0:ℝ)..S, r t) ≤ Real.exp (-30*M) := by
  have h := intervalIntegral.integral_mono_on hS (integrable_slab hS hc)
    (integrable_slab hS (continuousOn_const (c := Real.exp (-40*M)))) hr
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have hs : 1+S ≤ Real.exp (10*M) :=
    (show 1+S ≤ 10*M+1 by linarith).trans (Real.add_one_le_exp _)
  apply (add_le_add hE h).trans
  rw [← one_add_mul]
  exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

theorem strict_improvement {q G : Field}
    (hQ : 40 ≤ Q b j) (hβ : 0 ≤ β) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hq : SmoothPeriodic q) (hG : FinReg 7 G)
    (hb : SupBound δ 7 G (Q b j ^ β)) (he : size δ (q-G) ≤ 1)
    {w : Word} (hw : w.length ≤ 4) (x : Point) :
    |jet δ w q x| < Q b j ^ (β+3) / 2 := by
  have hf := FinReg.of_smooth hq 7
  have h := embedding_finite_reg ((hf.sub hG).mono (by decide : 6 ≤ 7)) hδ h₁ w hw x
  have hw' : w.length ≤ 7 := by omega
  rw [hf.sub_jet hG δ hw', Pi.sub_apply] at h
  have hP := Real.one_le_rpow (one_le_Q b j) hβ
  have hR : 34 < Q b j ^ 3 :=
    (by norm_num : (34:ℝ) < 40 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hQ _)
  have hlt := mul_lt_mul_of_pos_left hR (zero_lt_one.trans_le hP)
  rw [Real.rpow_add (Q_pos _ _), show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  have hp := abs_add_le (jet δ w q x - jet δ w G x) (jet δ w G x)
  rw [sub_add_cancel] at hp
  linarith only [h,hb w hw' x,he,hP,hlt,hp]

theorem local_accuracy {M : ℝ} {q G : Field} {O : Cut.Rotation}
    (hM : 256 ≤ M) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hq : SmoothPeriodic q) (hG : FinReg 7 G) (he : size δ (q-G) ≤ Real.exp (-20*M))
    (hO : ∀ z, PV.radius (O z) = PV.radius z)
    {x : Point} {W : Field} (hl : frame δ O G =ᶠ[𝓝 x] W) {w : Word} (hw : w.length ≤ 4) :
    |jet 1 w (frame δ O q - W) x| ≤ Real.exp (-19*M) := by
  have h := frame_error hq (hG.mono (by decide : 6 ≤ 7)) hδ h₁ hO hl hw
  have he' : 256 ≤ Real.exp M :=
    (show 256 ≤ M+1 by linarith).trans (Real.add_one_le_exp _)
  exact h.trans ((mul_le_mul he' he (size_nonneg _ _) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring))


variable {q G r χ : Path} {X : Velocity} {d : ℝ → ℝ}

/-- Single-interval recovery in the physical and rotating coordinates.
The hypothesis on W uses only equality in a neighborhood of the
point tested. There are no regularity assumptions on W away from it. -/
theorem recovery (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb₀ : 40 ≤ b) (hp : prefactor α D c ≤ b) (hβ : 0 ≤ β) (hm₀ : β+5 ≤ m)
    (hdur : S ≤ T b)
    (hq : Regular S q) (hG : FiniteTime.ClassicalPath S G (time S G))
    (hd : ContinuousOn d (Icc 0 S)) (hδ : ∀ t ∈ Icc 0 S, 0 < d t)
    (h₁ : ∀ t ∈ Icc 0 S, d t ≤ 1)
    (hr : ∀ t ∈ Ioo 0 S, FinReg 6 (r t))
    (hχ : ∀ t ∈ Ioo 0 S, Cut.Valid D (χ t))
    (hv : ∀ t ∈ Ioo 0 S, ContDiff ℝ ∞ (X t) ∧ Periodic (X t) ∧ divergence (X t) = 0)
    (hm : ∀ t ∈ Ioo 0 S, ∀ i,
      Margin (d t) (exterior (d t) (X t) i) (q t - G t) (c * H b j))
    (hb : ∀ t ∈ Icc 0 S, SupBound (d t) 7 (G t) (Q b j ^ β))
    (htr : ∀ t ∈ Ioo 0 S, ∀ x,
      time S q t x + fderiv ℝ (q t) x (active α a (X t) (q t) x) = 0)
    (hres : ∀ t ∈ Ioo 0 S, ∀ x,
      time S G t x + fderiv ℝ (G t) x (Cut.modelVelocity α a (X t) (χ t) (q t) (G t) x) = r t x)
    (hν : ∀ t ∈ Ioo 0 S, factor α a (d t) ≤ 4 * H b j)
    (hg : ∀ t ∈ Ioo 0 S, ∃ s, HasDerivAt d s t ∧ |s / d t| ≤ c * H b j)
    (hinit : size (d 0) (q 0 - G 0) ≤ Real.exp (-40 * Q b j ^ m))
    (hrsmall : ∀ t ∈ Icc 0 S, size (d t) (r t) ≤ Real.exp (-40 * Q b j ^ m))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    size (d t) (q t - G t) ≤ Real.exp (-20 * Q b j ^ m) ∧
    (∀ w : Word, w.length ≤ 4 → ∀ x, |jet (d t) w (q t) x| < Q b j ^ (β+3) / 2) ∧
    (∀ O : Cut.Rotation, (∀ z, PV.radius (O z) = PV.radius z) →
      ∀ x : Point, ∀ W : Field, frame (d t) O (G t) =ᶠ[𝓝 x] W →
      ∀ w : Word, w.length ≤ 4 →
        |jet 1 w (frame (d t) O (q t) - W) x| ≤ Real.exp (-19 * Q b j ^ m)) := by
  let M := Q b j ^ m
  let κ := Q b j ^ (β+4)
  have hQ := Q_pos b j
  have hM : 0 < M := Real.rpow_pos_of_pos hQ _
  have hκ : 0 < κ := Real.rpow_pos_of_pos hQ _
  have hS : S ≤ M := (hdur.trans (time_le_Q hb₀ j)).trans
    (Real.self_le_rpow_of_one_le (one_le_Q _ _) (by linarith))
  let R : ℝ → ℝ := fun _ => Real.exp (-40*M)
  have hrc : ContinuousOn R (Icc 0 S) := continuousOn_const
  have hE := residual_budget hq.positive.le hS hinit hrc (fun _ _ => le_rfl)
  have hl : κ * S ≤ 10 * M := by
    simpa only [Finset.range_one, Finset.sum_singleton] using total_growth hb₀ hm₀ j
      (N := 1) (s := fun _ => S) (by simpa using hdur)
  have hsm : (size (d 0) (q 0 - G 0) + ∫ t in (0:ℝ)..S, R t) *
      Real.exp (κ*S) ≤ Real.exp (-20 * M) := by
    apply (mul_le_mul hE (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    unfold M
    ring
  have hlt : Real.exp (-20*M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs (u : ℝ) (h : u ∈ Ioo 0 S) : ∃ s, HasDerivAt d s u ∧
      growth (factor α a (d u)) (Cut.constant α D) (c * H b j) 16 (Q b j ^ β) +
        5 * |s / d u| ≤ κ := by
    obtain ⟨s,hs',hlog⟩ := hg u h
    have hν₀ : 0 ≤ factor α a (d u) :=
      mul_nonneg ha (Real.rpow_nonneg (hδ u (Ioo_subset_Icc_self h)).le _)
    exact ⟨s,hs',growth_scale hα hb₀ hp hc hβ hν₀ (hν u h) le_rfl hlog le_rfl⟩
  have he := (finite_comparison (X := X) (χ := χ) (r := r)
    hα hu ha (mul_nonneg hc (H_pos b j).le) (Real.rpow_nonneg hQ.le β) hκ.le
    hq hG hd hδ (fun u h => h₁ u (Ioo_subset_Icc_self h)) hrc.integrableOn_Icc hrsmall hr hχ hv hm
    (fun u h => hb u (Ioo_subset_Icc_self h)) htr hres hs (hsm.trans_lt hlt) ht).trans hsm
  exact ⟨he, fun _ hw x => strict_improvement (large_Q hb₀ j) hβ (hδ _ ht) (h₁ _ ht)
      (hq.slice ht) (hG.1 _ ht) (hb t ht) (he.trans hlt.le) hw x,
    fun _ hO _ _ hl _ hw => local_accuracy (large_budget hb₀ (by linarith : 2 ≤ m) j)
      (hδ _ ht) (h₁ _ ht) (hq.slice ht) (hG.1 _ ht) he hO hl hw⟩

end GsqgSingular.GlobalEnergy
