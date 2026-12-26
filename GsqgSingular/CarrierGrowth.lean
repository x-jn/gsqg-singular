/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierLead
public import GsqgSingular.CarrierDerivative

@[expose] public section

/-!
# Velocity of a crest for the uncut graph potential

At horizontal phase zero the exact graph velocity is strictly negative
throughout the positive strip. The error estimate is uniform on the full
positive amplitude window, including arbitrarily small amplitudes.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal.VerticalJet PacketBudget Filter

variable {α ε R ρ B L Ω c ω r y μ : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {f : ℝ → ℂ} {Z : Coeff}

def radial (Z : Coeff) : Coeff := fun j k => (j:ℂ) • Z j k

theorem synth_radial (Z : Coeff) (j : ℕ) (x y : ℝ) :
    synth (radial Z) j x y = (j:ℂ) * synth Z j x y := by
  simp only [synth,radial,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem radial_identity (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    r * deriv (fun t => displacement p Z t (x,y)) r = displacement p (radial Z) r (x,y) := by
  have h₁ : HasDerivAt (fun t => displacement p Z t (x,y)) (dr p Z r x y).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_r _ _ _ _ _)
  rw [h₁.deriv]
  simpa only [one_mul,mul_one,Complex.re_ofReal_mul,Complex.ofReal_natCast,displacement,
    polynomial,synth_radial] using congrArg Complex.re (rate_dr p Z r x y 1)

theorem Solution.radial_remainder (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (hR : Resolves α ε ω μ φ)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z) (hc : Controlled p ε μ Z D)
    (hr : 0 ≤ r) (hr' : r ≤ μ) (m a b : ℕ) (hab : a+b ≤ m)
    (x : ℝ) (hy : y ∈ domain ε) :
    ‖mixed ε a b (traceValue 2 p 0 (radial Z) (fun _ => 1) r) x y‖ ≤
      remainderCost p m D * p * (r/μ) * r := by
  have hreg : ∀ j k, Regular ε (radial Z j k) := fun j k => (s.regular j k).smul _
  have h₁ (j : ℕ) (hj : j ∈ Icc 2 p) (k : ℤ) (hk : k ∈ shell j) :
      r^j * size ε m (radial Z j k) ≤ traceEnvelope D m j k * p * (r/μ) * r := by
    have he := s.remainder_mode H hR hμ hu hD hc hr hr' m j hj k hk
    have hn : (j : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hj).2
    rw [radial,size_smul H.small H.upper (s.regular j k),Complex.norm_natCast]
    calc
      _ = j * (r^j * size ε m (Z j k)) := by ring
      _ ≤ p * (traceEnvelope D m j k * (r/μ) * r) := mul_le_mul hn he
        (mul_nonneg (pow_nonneg hr _) ((s.regular j k).size_nonneg H.small H.upper))
        (Nat.cast_nonneg p)
      _ = _ := by ring
  have h₂ := mixed_trace hreg H.small H.upper (i := 0) (a := a) (b := b)
    (Cutoff.one m) (by omega) (by omega : b ≤ m)
    (C := fun j k => traceEnvelope D m j k * p * (r/μ)) hr h₁ x hy
  simpa only [traceCost,remainderCost,sum_mul,mul_assoc] using h₂

def growthCost (p : ℕ) (D : coefficientData) (CQ : ℕ → ℕ → ℝ) :=
  |CQ 1 0| + remainderCost p 0 D * p

theorem growthCost_nonneg (p : ℕ) (D : coefficientData) (CQ : ℕ → ℕ → ℝ) :
    0 ≤ growthCost p D CQ :=
  add_nonneg (abs_nonneg _) (mul_nonneg (remainderCost_nonneg ..) (Nat.cast_nonneg _))

theorem WaveAt.velocity_leading (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hp : 1 ≤ p) (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ))) (x : ℝ) (hy : y ∈ domain ε) :
    |deriv (fun t => potentialChange α ω φ p Z r t y) x -
      L^(-40:ℝ)*r * GraphKernel.firstWave f (x,y)| ≤ growthCost p D CQ * r^2 := by
  have hprob := h.probability
  have he := (w.velocity_error hρ hB hr x hy).2
  obtain ⟨H,_,_,ht,_,_,_,_,hR,s,hc,_⟩ := w
  let μ := L^(-40:ℝ)
  have hμ : 0 < μ := ht.small.1
  have hr' : r ≤ μ := hr.2.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have h₁ := s.radial_remainder H hR hμ ht.small.2 hD hc hr.1 hr' 0 0 0
    (by decide) x hy
  simp only [mixed,iteratedDerivWithin_zero,iteratedDeriv_zero,Real.norm_eq_abs] at h₁
  have h₂ : |μ*r * deriv (fun t => displacement p Z t (x,y)) r -
      μ*r * GraphKernel.firstWave f (x,y)| ≤ remainderCost p 0 D * p * r^2 := by
    rw [mul_assoc,mul_assoc,←mul_sub,radial_identity,remainder_expansion hp,
      synth_radial,Nat.cast_one,one_mul,s.first_wave x hy,Complex.ofReal_re,
      add_sub_cancel_left,abs_mul,abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left h₁ hμ.le).trans (le_of_eq ?_)
    field_simp
    ring
  have h₃ : 0 ≤ r/μ := div_nonneg hr.1 hμ.le
  have h₄ : r/μ ≤ 1 := (div_le_one hμ).mpr hr'
  refine (abs_sub_le _ (μ*r * deriv (fun t => displacement p Z t (x,y)) r) _).trans ?_
  rw [growthCost,add_mul]
  refine add_le_add (he.trans ?_) h₂
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self (CQ 1 0)) (sq_nonneg r)) (pow_nonneg h₃ _)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₃ h₄))

/-- The physical variable is X with phase ωX. This is the full primitive,
including the constant flat contribution. -/
def alongGraph (α ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r y X : ℝ) :=
  GraphLevel.graphPotential (GraphKernel.potential α (GraphKernel.greenConstant α))
    ω (GraphLevel.signedDensity φ) (displacement p Z r) (ω*X,y)

theorem WaveAt.alongGraph_derivative (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)))
    (X : ℝ) (hy : y ∈ domain ε) :
    HasDerivAt (alongGraph α ω φ p Z r y)
      (ω * deriv (fun t => potentialChange α ω φ p Z r t y) (ω*X)) X := by
  let D₀ := GraphLevel.graphPotential (GraphKernel.potential α (GraphKernel.greenConstant α))
    ω (GraphLevel.signedDensity φ) 0 (0,y)
  have hf := (w.velocity_error hρ hB hr (ω*X) hy).1.hasDerivAt
  have hg : HasDerivAt (fun t : ℝ => ω*t) ω X := by
    simpa using (hasDerivAt_id' X).const_mul ω
  have he : (fun t => potentialChange α ω φ p Z r t y) ∘ (fun t => ω*t) =
      fun t => alongGraph α ω φ p Z r y t - D₀ := rfl
  have hd := (hf.comp X hg).add_const D₀
  rw [he] at hd
  simpa only [sub_add_cancel,mul_comm] using hd

theorem WaveAt.crest_velocity (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hp : 1 ≤ p) (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hL : 1 ≤ L) (hc : 0 < c)
    (hs : growthCost p D CQ * L^(-38:ℝ) ≤ c)
    (hr : r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ))) (hy : y ∈ Band.I ε) :
    let v := deriv (alongGraph α ω φ p Z r y) 0
    v ≤ -(ω * L^(-40:ℝ) * c * r) ∧ -(ω * L^(-40:ℝ) * c * r) < 0 := by
  have hprob := h.probability
  have hy' : y ∈ domain ε := Or.inr hy
  have hr' : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)) := ⟨hr.1.le,hr.2⟩
  have he := (abs_le.mp (w.velocity_leading hp hD hρ hB hL hr' 0 hy')).2
  have hg := (w.alongGraph_derivative hρ hB hr' 0 hy').deriv
  obtain ⟨_,hω,_,ht,_,_,_,hpos,_⟩ := w
  let μ := L^(-40:ℝ)
  have hμ : 0 < μ := ht.small.1
  have hf : GraphKernel.firstWave f (0,y) = -2 * (f y).re := by
    simp [GraphKernel.firstWave,GraphKernel.phase]
  rw [hf] at he
  rw [mul_zero] at hg
  have hv := (mul_le_mul_of_nonneg_left (ratio_bound hL hr.2).1
    (growthCost_nonneg p D CQ)).trans hs
  rw [←mul_div_assoc] at hv
  have hu := (div_le_iff₀ hμ).mp hv
  have hm : deriv (fun t => potentialChange α ω φ p Z r t y) 0 ≤ -(μ*c*r) := by
    linarith only [he,mul_le_mul_of_nonneg_right hu hr.1.le,
      mul_le_mul_of_nonneg_left (hpos y hy) (mul_pos hμ hr.1).le]
  refine ⟨hg.trans_le ?_,neg_neg_of_pos (mul_pos (mul_pos (mul_pos hω hμ) hc) hr.1)⟩
  simpa only [mul_neg,mul_assoc] using mul_le_mul_of_nonneg_left hm hω.le

theorem moving_wave (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
        ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff),
          WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z ∧
          ∀ r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ)), ∀ y ∈ Band.I ε,
            displacement p Z r (0,y) ≤ -(c*r) ∧ -(c*r) < 0 ∧
            deriv (alongGraph α ω φ p Z r y) 0 ≤ -(ω * L^(-40:ℝ) * c * r) ∧
            -(ω * L^(-40:ℝ) * c * r) < 0 := by
  obtain ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,hW⟩ := separated_wave s h hp hB hρ
  refine ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,?_⟩
  filter_upwards [hW,power_small (growthCost p D CQ)
    (by norm_num : (-38:ℝ) < 0) hc] with L hL hs
  rw [Real.rpow_zero,mul_one] at hs
  obtain ⟨ω,f,Z,w,hw⟩ := hL.2
  exact ⟨hL.1,ω,f,Z,w,fun r hr y hy =>
    ⟨(hw r hr y hy).1,(hw r hr y hy).2,w.crest_velocity hp hD hρ hB hL.1 hc hs hr hy⟩⟩

end GsqgSingular.Carrier
