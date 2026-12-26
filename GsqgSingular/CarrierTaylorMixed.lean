/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierSeriesJet
public import GsqgSingular.CarrierUniformGraph

@[expose] public section

/-!
# Uniform estimates for arbitrary mixed derivatives of the true Taylor error

The constants do not depend on the sign of the amplitude or the
Taylor order q of the potential. The displacement degree p stays fixed.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Horizontal Horizontal.VerticalJet PacketBudget Filter

variable {α ε R ρ B L Ω c κ r y : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p q m a b : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {F : Coeff} {G : Point → ℝ}

theorem vertical_real_bound (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (v : Jet (domain ε) b) {g : ℝ → ℝ}
    (h : ∀ y ∈ domain ε, g y = (value 0 v y).re) (hy : y ∈ domain ε) :
    ‖iteratedDerivWithin b g (domain ε) y‖ ≤ ‖v‖ := by
  obtain ⟨hE,hd⟩ := domain_geometry h₀ hε
  have he (n : ℕ) (hn : n ≤ b) :
      Set.EqOn (iteratedDerivWithin n g (domain ε))
        (fun u => (value n v u).re) (domain ε) := by
    induction n with
    | zero => exact fun u hu => by rw [iteratedDerivWithin_zero]; exact h u hu
    | succ n ih =>
      intro u hu
      rw [iteratedDerivWithin_succ]
      have ht : HasDerivWithinAt (fun w => (value n v w).re)
          (value (n+1) v u).re (domain ε) u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _
          (deriv_component _ _ hE v hn hu)
      exact (ht.congr_of_mem (fun _ hw => ih (by omega) hw) hu).derivWithin (hd _ hu)
  rw [he b le_rfl hy,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    ((value_le b v y).trans (norm_component_le _ _ b v))

theorem mixed_infinite (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hF : ∀ j k, Regular ε (F j k))
    (hs : ∀ i, Summable (remainderMass q ε ρ B |r| i b F))
    (he : ∀ x, ∀ y ∈ domain ε, HasSum
      (fun n : ℕ => ((r:ℂ)^(n+(q+1)) * synth F (n+(q+1)) x y).re) (G (x,y)))
    (a : ℕ) (x : ℝ) (hy : y ∈ domain ε) :
    ‖mixed ε a b G x y‖ ≤ ∑' n, remainderMass q ε ρ B |r| a b F n := by
  choose V hv using fun j k => hF j k b
  have hV (j k) : ‖V j k‖ ≤ size ε b (F j k) := by rw [←hv,size_value h₀ hε]
  unfold mixed
  refine le_trans (vertical_real_bound h₀ hε (jetSeries V r q a x) ?_ hy)
    (jetSeries_bound hρ hB hV (hs a) x)
  intro u hu
  have e : (fun t => G (t,u)) =
      fun t => (value 0 (jetSeries V r q 0 t) u).re :=
    funext fun t => (he t u hu).unique (jetSeries_eval hρ hB hV hv (hs 0) t ⟨u,hu⟩)
  rw [e]
  exact congrFun (jetSeries_iterated hρ hB hV hs a ⟨u,hu⟩) x

/-- A single detuning threshold for positive and negative amplitudes,
all Taylor orders of the potential and all spatial derivatives. -/
theorem mixed_detuning (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ C : ℕ → ℕ → ℝ, ∀ᶠ L : ℝ in atTop, ∀ κ f Z,
      WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z →
      ∀ r : ℝ, |r| ≤ L^(-40:ℝ) → ∀ q ≥ 1, ∀ (a b : ℕ) x, ∀ y ∈ domain ε,
        ‖mixed ε a b (taylorError α ε κ φ p Z q r) x y‖ ≤
          C a b * |r|^2 * (|r|/L^(-40:ℝ))^(q-1) := by
  obtain ⟨A,hA⟩ := masses (R₀ := R) (Ω := Ω) (c := c) (h := h)
    (C₂ := C₂) (C₁ := C₁) (CQ := CQ) hD (zero_le_one.trans hB) hρ
  refine ⟨A,?_⟩
  filter_upwards [hA,PacketBudget.threshold (2 * waveRadius p 1 Ω D)]
    with L hA' hL κ f Z w r hr q hq a b x y hy
  have hM := fun a => hA' κ f Z w a b q hq |r| ⟨abs_nonneg _,hr⟩
  obtain ⟨H,_,hκ,_,_,_,hf,_,hR,s,hc,_⟩ := w
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL.1) (-40:ℝ)
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.1 (by norm_num)
  have hs (t : ℝ) {u : ℝ} (hu' : u ∈ domain ε) :=
    actual_closed H hκ hμ hu s.regular (s.mean H hR) (s.real H hR hf) hD hc hL.2 hr t hu'
  exact (mixed_infinite H.small H.upper hρ hB (s.potential H) (fun i => (hM i).1)
    (G := taylorError α ε κ φ p Z q r)
    (fun t _ ht => error_hasSum t (hs t ht) q) a x hy).trans (hM a).2

end GsqgSingular.Carrier
