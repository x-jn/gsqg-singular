/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticePhysical
public import GsqgSingular.Horizontal.LatticeProjection

@[expose] public section

/-!
# Physical error of the projected source

The selection contains the nonzero modes below the cap. Its complement
may include zero, since the horizontal derivative annihilates that
coefficient. The radius is spent after taking the derivative.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε d R : ℝ} {m n : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

def selected (I : Set ℤ) (F : Space G K W (domain ε) m) :=
  (project G K W I).map (domain ε) m F

theorem selected_coeff (I : Set ℤ) (F : Space G K W (domain ε) m) (i : ℤ) :
    coeff (selected I F) i = I.indicator (coeff F) i := project_coeff _ _ _

theorem selected_norm (I : Set ℤ) (F : Space G K W (domain ε) m) :
    ‖selected I F‖ ≤ ‖F‖ := project_contract I F

theorem omitted_eq (I : Set ℤ) (F : Space G K W (domain ε) m) :
    F - selected I F = selected Iᶜ F := by
  refine Capped.ext fun i => ?_
  rw [coeff_sub,selected_coeff,selected_coeff]
  by_cases hi : i ∈ I <;> simp [hi]

theorem omitted_dx_zero (I : Set ℤ) (hI : ∀ i, i ≠ 0 → |G.freq i| ≤ R → i ∈ I)
    (F : Space G K W (domain ε) m) (hn : n+1 ≤ m)
    (i : ℤ) (hi : |G.freq i| < R) (s : Window a) :
    coeff (dx hn (F - selected I F)) i s = 0 := by
  rw [dx_coeff]
  by_cases h : i = 0
  · simp [h,G.freq_zero]
  · rw [omitted_eq,selected_coeff,indicator_of_notMem (show i ∉ Iᶜ from
      not_not.mpr (hI _ h hi.le))]
    simp

theorem omitted_extension (hd : 0 ≤ d) (hR : 0 ≤ R) (hρ : ∀ t, d ≤ W.ρ t)
    (I : Set ℤ) (hI : ∀ i, i ≠ 0 → |G.freq i| ≤ R → i ∈ I)
    (F : Space G (ENNReal.ofReal R) W (domain ε) m) (hn : n+1 ≤ m) :
    ∃ v : Space G (ENNReal.ofReal R) (removeRadius W) (domain ε) n,
      ‖v‖ ≤ Real.exp (-(d*R)) * ‖F‖ ∧
      ∀ i s, coeff (dx hn (F - selected I F)) i s = coeff v i s := by
  let M := high (U := W) (W := removeRadius W) G (ENNReal.ofReal R)
    hd hR (fun _ => le_rfl) (fun t => (zero_add d).trans_le (hρ t)) (fun _ => le_rfl)
  let U := dx hn (F - selected I F)
  have hc : M.cost = Real.exp (-(d*R)) := by
    change Real.exp (-(d * height (ENNReal.ofReal R) R)) = _
    rw [height_finite hR,abs_of_nonneg hR,min_self]
  refine ⟨M.map (domain ε) n U,(M.sum_bound U).trans ?_,?_⟩
  · rw [hc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (dx_norm hn _).trans ?_
    rw [omitted_eq]
    exact selected_norm _ _
  · intro i s
    rw [Mask.coefficient,smul_apply]
    change coeff U i s = (if R ≤ |G.freq i| then (1:ℂ) else 0) • coeff U i s
    split
    · rw [one_smul]
    · next h =>
        rw [zero_smul]
        exact omitted_dx_zero I hI F hn i (lt_of_not_ge h) s

def projectionError (ha : a ≤ 0) (I : Set ℤ) (F : Space G K W (domain ε) m)
    (β : ℝ) (s : Window a) (x y : ℝ) : ℝ :=
  -β * deriv (fun r => graph ha (F - selected I F) ((s,r),y)) x

theorem projection_error_bound (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hρ : ∀ t, d ≤ W.ρ t)
    (I : Set ℤ) (hI : ∀ i, i ≠ 0 → |G.freq i| ≤ R → i ∈ I)
    (F : Space G (ENNReal.ofReal R) W (domain ε) m) (hn : n+1 ≤ m)
    (β : ℝ) (s : Window a) :
    Estimates.Bounded (Estimates.domain ε) n
      (2^n * W.w s * (|β| / W.ω s * (Real.exp (-(d*R)) * ‖F‖)))
      (fun p : Point => projectionError ha I F β s (W.ω s*p.1) p.2) := by
  obtain ⟨v,hv,hc⟩ := omitted_extension hd hR hρ I hI F hn
  let Y := (↑(-β / W.ω s) : ℂ) • v
  have hb : ‖Y‖ ≤ |β| / W.ω s * (Real.exp (-(d*R)) * ‖F‖) := by
    unfold Y
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (W.ω_pos s)]
    exact mul_le_mul_of_nonneg_left hv (div_nonneg (abs_nonneg _) (W.ω_pos s).le)
  apply ((graph_bound ha he he' Y s).enlarge
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (W.w_pos _).le))).congr
  intro p hp
  let y : domain ε := ⟨p.2,bands_eq_domain ε ▸ hp.2⟩
  change projectionError ha I F β s (W.ω s*p.1) p.2 =
    graph ha Y ((s,W.ω s*p.1),y)
  unfold Y projectionError
  rw [(horizontal ha hn _ s _ hp.2).deriv,graph_smul,
    graph_congr ha (fun i => hc i s)]
  rw [← mul_div_assoc,div_mul_eq_mul_div]

end GsqgSingular.GraphLevel.Lattice
