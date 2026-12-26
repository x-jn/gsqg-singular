/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierUniqueness
public import GsqgSingular.CarrierActual

@[expose] public section

/-!
# Local uniqueness for the full primitive with the exact error removed

A competing table need not satisfy any of the uniform small-parameter
bounds. The graph potential for that table is analytic on a possibly
smaller interval about zero. This local fact suffices for uniqueness.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Horizontal.VerticalJet PacketBudget

variable {α ε ω μ r₀ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p : ℕ} {Z V : Coeff}

theorem local_series (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y) :
    ∃ δ > 0, ∀ r : ℝ, |r| ≤ δ → ∀ x, ∀ y ∈ domain ε,
      HasSum (correction α ε ω φ p Z r x y)
        ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (line α ε ω φ Z) r x y) ∧
      HasSum (fun n => correction α ε ω φ p Z r x y (n+(p+1)))
        ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (bundle α ε ω φ p Z) r x y) := by
  let D (b : ℕ) := amplitudeSize ε Z (b+1)
  have hD (b : ℕ) (a : ℕ × ℤ) (_ : a ∈ pairs p) : 0 ≤ D b a :=
    (hZ a.1 a.2).size_nonneg H.small H.upper
  obtain ⟨L,hL,hs⟩ := (PacketBudget.threshold (2 * waveRadius p 1 ω D)).exists
  have hL' := zero_lt_one.trans_le hL
  have hm := Real.rpow_pos_of_pos hL' (-40:ℝ)
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hc : Controlled p ε (L^(-40:ℝ)) Z D := by
    intro b a ha
    exact le_mul_of_one_le_right (hD b a ha) (one_le_pow₀ ((one_le_inv₀ hm).mpr hu))
  refine ⟨L^(-78:ℝ),Real.rpow_pos_of_pos hL' _,?_⟩
  intro r hr x y hy
  have hi := actual_series_of_bounds H le_rfl hL hp hZ hz hre hD hc hs hr x hy
  exact ⟨hi,tail_identity hi⟩


/-- The competing polynomial is real on the given positive interval and
has the support specified in the wave theorem. No reflection property or
coefficient equation is assumed. -/
theorem Solution.unique_actual (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hp : 1 ≤ p) (hr : 0 < r₀) (h₁ : V 1 = seed ε f)
    (hV : ∀ j k, Regular ε (V j k))
    (hs : ∀ j k, V j k ≠ 0 → 1 ≤ j ∧ j ≤ p ∧ k ∈ harmonics j)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p V r (x,y):ℂ) = polynomial p V r x y)
    (h : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      ω*μ*r * deriv (fun t => displacement p V t (x,y)) r =
        ω * deriv (fun t => potentialChange α ω φ p V r t y -
          (truncationError α ε ω φ p V r t y).re) x) : V = Z := by
  have h₀ : V 0 = 0 := by
    funext k
    exact Classical.byContradiction fun hk => Nat.not_succ_le_zero _ (hs 0 k hk).1
  have hf (j) (hj : p < j) : V j = 0 := by
    funext k
    exact Classical.byContradiction fun hk => hj.not_ge (hs j k hk).2.1
  have hs' (j k) (hk : k ∉ shell j) : V j k = 0 :=
    Classical.byContradiction fun hv => hk (mem_harmonics.mp (hs j k hv).2.2).2
  have hz (j) : V j 0 = 0 :=
    Classical.byContradiction fun hv => (mem_harmonics.mp (hs j 0 hv).2.2).1 rfl
  have hre (r x y) : (displacement p V r (x,y) : ℂ) = polynomial p V r x y :=
    real_of_conj (polynomial_conj (conj_of_real hr hV hf h₀ hs' he) p r x y)
  obtain ⟨δ,hδ,hδ'⟩ := local_series H hp hV hz hre
  refine s.unique_truncated H R (lt_min hr hδ) h₀ h₁ hf hV hs'
    (fun _ _ x y _ => hre _ x y) ?_
  intro r hr' x y hy
  have hδr : |r| ≤ δ := (abs_of_pos hr'.1).trans_le
    (hr'.2.le.trans (min_le_right _ _))
  have h' := h r ⟨hr'.1,hr'.2.trans_le (min_le_left _ _)⟩ x y hy
  have hi (t : ℝ) :
      potentialChange α ω φ p V r t y - (truncationError α ε ω φ p V r t y).re =
        displacement p (bundle α ε ω φ p V) r (t,y) := by
    rw [truncationError,(hδ' r hδr t y hy).2.tsum_eq,
      Complex.sub_re,Complex.ofReal_re,sub_sub_cancel]
    rfl
  simpa only [hi] using h'

end GsqgSingular.Carrier
