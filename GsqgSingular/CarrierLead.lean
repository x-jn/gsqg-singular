/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierWave
public import GsqgSingular.CarrierTrace

@[expose] public section

/-!
# Nonvanishing of the physical graph

The displacement approaches its prescribed first variation uniformly
after division by the amplitude. At horizontal phase zero its sign
is fixed on the whole positive strip for all positive packet amplitudes.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal.VerticalJet PacketBudget Filter

variable {p j : ℕ} {r μ C X α ε R ρ B L Ω c ω : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {f : ℝ → ℂ} {Z : Coeff}

theorem linearized_error (hμ : 0 < μ) (hr : 0 ≤ r) (hr' : r ≤ μ)
    (hj : 2 ≤ j) (hC : 0 ≤ C) (hX : X ≤ C * μ⁻¹^(j-1)) :
    r^j * X ≤ (C * (r/μ)) * r := by
  have h₁ : r*μ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hμ).mpr hr'
  have h₂ : r^j = r^2 * r^(j-2) := by rw [←pow_add,Nat.add_sub_of_le hj]
  refine (mul_le_mul_of_nonneg_left hX (pow_nonneg hr j)).trans ?_
  calc
    _ = (C * (r/μ)) * r * (r*μ⁻¹)^(j-2) := by
      rw [h₂,show j-1=j-2+1 by omega,pow_succ μ⁻¹ (j-2),mul_pow,div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₁)


def remainderCost (p m : ℕ) (D : coefficientData) :=
  traceCost 2 p m 1 (traceEnvelope D m)

theorem remainderCost_nonneg (p m : ℕ) (D : coefficientData) : 0 ≤ remainderCost p m D :=
  traceCost_nonneg zero_le_one (fun _ _ => le_max_right _ _) _ _ _

theorem remainder_expansion (hp : 1 ≤ p) (Z : Coeff) (r x y : ℝ) :
    displacement p Z r (x,y) = r * (synth Z 1 x y).re +
      traceValue 2 p 0 Z (fun _ => 1) r (x,y) := by
  have he : Icc 1 p = insert 1 (Icc 2 p) := by
    ext j
    rw [mem_Icc,mem_insert,mem_Icc]
    omega
  rw [displacement,polynomial,he,sum_insert (by simp),pow_one,
    Complex.add_re,Complex.re_ofReal_mul]
  simp only [traceValue,horizontal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    iteratedDeriv_zero,localizedMode,Complex.ofReal_one,one_pow,one_mul,
    synth,mul_sum,mul_assoc]

theorem Solution.remainder_mode (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (hR : Resolves α ε ω μ φ)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z) (hc : Controlled p ε μ Z D)
    (hr : 0 ≤ r) (hr' : r ≤ μ) (m : ℕ) (j : ℕ) (hj : j ∈ Icc 2 p)
    (k : ℤ) (hk : k ∈ shell j) :
    r^j * size ε m (Z j k) ≤ traceEnvelope D m j k * (r/μ) * r := by
  obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
  refine linearized_error hμ hr hr' hj' (le_max_right _ _) ?_
  by_cases hz : k = 0
  · rw [hz,s.mean H hR j,size_zero H.small H.upper]
    exact mul_nonneg (le_max_right _ _) (by positivity)
  have hv : (j,k) ∈ pairs p := mem_pairs.mpr
    ⟨by omega,hj'',mem_harmonics.mpr ⟨hz,hk⟩⟩
  exact (hc.split H.small H.upper s.regular hμ hu hD m _ hv).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem Solution.remainder (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (hR : Resolves α ε ω μ φ)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z) (hc : Controlled p ε μ Z D)
    (hr : 0 ≤ r) (hr' : r ≤ μ) (m a b : ℕ) (hab : a+b ≤ m)
    (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    ‖mixed ε a b (traceValue 2 p 0 Z (fun _ => 1) r) x y‖ ≤
      remainderCost p m D * (r/μ) * r := by
  have h₁ := s.remainder_mode H hR hμ hu hD hc hr hr' m
  have h₂ := mixed_trace s.regular H.small H.upper (i := 0) (a := a) (b := b)
    (Cutoff.one m) (by omega) (by omega : b ≤ m)
    (C := fun j k => traceEnvelope D m j k * (r/μ)) hr h₁ x hy
  simpa only [traceCost,remainderCost,sum_mul,mul_assoc] using h₂

theorem WaveAt.leading (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hp : 1 ≤ p) (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z)
    (hL : 1 ≤ L) (hr : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)))
    (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    |displacement p Z r (x,y) - r * GraphKernel.firstWave f (x,y)| ≤
      remainderCost p 0 D * L^(-38:ℝ) * r := by
  have hprob := h.probability
  obtain ⟨H,_,_,ht,_,_,_,_,hR,s,hc,_⟩ := w
  have hr' : r ≤ L^(-40:ℝ) :=
    hr.2.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have he := s.remainder H hR ht.small.1 ht.small.2 hD hc hr.1 hr' 0 0 0
    (by decide) x hy
  simp only [mixed,iteratedDerivWithin_zero,iteratedDeriv_zero,Real.norm_eq_abs] at he
  rw [remainder_expansion hp,s.first_wave x hy,Complex.ofReal_re,add_sub_cancel_left]
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ratio_bound hL hr.2).1 (remainderCost_nonneg ..)) hr.1)


theorem WaveAt.separated (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hp : 1 ≤ p) (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z)
    (hL : 1 ≤ L) (hc : 0 < c) (hs : remainderCost p 0 D * L^(-38:ℝ) ≤ c)
    (hr : r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ))) {y : ℝ} (hy : y ∈ Band.I ε) :
    displacement p Z r (0,y) ≤ -(c*r) ∧ -(c*r) < 0 := by
  have hprob := h.probability
  have he := (abs_le.mp (w.leading hp hD hL ⟨hr.1.le,hr.2⟩ 0
    (show y ∈ domain ε from Or.inr hy))).2
  obtain ⟨_,_,_,_,_,_,_,hpos,_⟩ := w
  have hf : GraphKernel.firstWave f (0,y) = -2 * (f y).re := by
    simp [GraphKernel.firstWave,GraphKernel.phase]
  rw [hf] at he
  refine ⟨?_,neg_neg_of_pos (mul_pos hc hr.1)⟩
  linarith only [he,mul_le_mul_of_nonneg_right hs hr.1.le,
    mul_le_mul_of_nonneg_right (hpos y hy) hr.1.le]

theorem separated_wave (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
        ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff),
          WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z ∧
          ∀ r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ)), ∀ y ∈ Band.I ε,
            displacement p Z r (0,y) ≤ -(c*r) ∧ -(c*r) < 0 := by
  obtain ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,hW⟩ := wave s h hp hB hρ
  refine ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,?_⟩
  filter_upwards [hW,power_small (remainderCost p 0 D)
    (by norm_num : (-38:ℝ) < 0) hc] with L hL hs
  rw [Real.rpow_zero,mul_one] at hs
  obtain ⟨ω,f,Z,w⟩ := hL.2
  exact ⟨hL.1,ω,f,Z,w,fun _ hr _ hy => w.separated hp hD hL.1 hc hs hr hy⟩

end GsqgSingular.Carrier
