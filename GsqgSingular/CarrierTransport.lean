/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierMaterial
public import GsqgSingular.CarrierPhysical
public import GsqgSingular.GraphLevelPeriodic

@[expose] public section

/-!
# Material residual of the finite wave

The same polynomial and the same constants control the graph error and
the material error of the associated smooth scalar. The kernel here is
the full plane kernel. The scalar is periodic horizontally and compactly
supported vertically. No exact evolution is inferred from this estimate.
-/

noncomputable section
namespace GsqgSingular.Carrier

open GraphLevel Horizontal.VerticalJet Filter PacketBudget
open scoped ContDiff

variable {α ε R ρ B L Ω c κ t P : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {f : ℝ → ℂ} {Z : Coeff}

theorem WaveAt.normal_error (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (ht : t ≤ 0) (X y : ℝ) (hy : y ∈ bands ε) :
    let r := carrierAmplitude L κ t
    let G := motion p Z L κ
    let μ := L^(-40:ℝ)
    |deriv (alongGraph α κ φ p Z r y) X -
      fderivWithin ℝ G (shape (Set.Iic 0) (bands ε)) ((t,κ*X),y) ((1,0),0)| ≤
        Ω * |CQ 1 0| * r^2 * (r/μ)^(p-1) := by
  intro r G μ
  have hprob := h.probability
  have hy' : y ∈ domain ε := carrier_domain ε ▸ hy
  have hw := w
  obtain ⟨H,hκ,hΩ,ht',_,_,_,_,_,s,_⟩ := hw
  have hr := amplitude_bounds hL hκ.le ht
  have hr' : r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)) := ⟨hr.1.le,hr.2⟩
  have hμ : 0 < μ := ht'.small.1
  have hg := w.alongGraph_derivative hρ hB hr' X hy'
  have he := (w.velocity_error hρ hB hr' (κ*X) hy').2
  have ht₁ : ContDiffOn ℝ 1 G (shape (Set.Iic 0) (bands ε)) :=
    (motion_smooth s.regular H.small H.upper p L κ _).of_le (by simp)
  have ht₂ := graph_time (uniqueDiffOn_Iic 0) (show t ∈ Set.Iic 0 from ht)
    hy ht₁ (motion_time p Z L κ t (κ*X) y).hasDerivWithinAt
  rw [hg.deriv,ht₂,mul_assoc κ (L^(-40:ℝ)) r,mul_assoc κ,
    ←mul_sub,abs_mul,abs_of_pos hκ]
  refine (mul_le_mul_of_nonneg_left he hκ.le).trans ?_
  have hr₀ : 0 < r := hr.1
  have h₀ : 0 ≤ (r/μ)^(p-1) := by positivity
  conv_rhs => rw [mul_assoc Ω _ (r^2),mul_assoc Ω]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
    (mul_le_mul_of_nonneg_right hΩ (by positivity))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg r)) h₀

theorem WaveAt.material_error (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hc : waveTraceCost p 1 D * L^(-78:ℝ) ≤ 1/16)
    (hP : 0 ≤ P) (hp : ∀ y ∈ bands ε, |signedDensity φ y| ≤ P)
    (ht : t ≤ 0) (z : Point) :
    let r := carrierAmplitude L κ t
    let μ := L^(-40:ℝ)
    |materialError (uncut α) (Set.Iic 0) (sheet φ p Z L κ) t z| ≤
      (Ω * |CQ 1 0| * (2*P)) * r^2 * (r/μ)^(p-1) := by
  intro r μ
  have hprob := h.probability
  have hA := (w.admissible hD hL hc).1
  have hs := (w.sheet_identity hD hL hc).1
  have he := w.normal_error hρ hB hL ht
  obtain ⟨_,hκ,hΩ,hμ,_⟩ := w
  have h₁ : 0 < Ω := hκ.trans_le hΩ
  have h₂ : 0 < μ := hμ.small.1
  have h₃ : 0 < r := (amplitude_bounds hL hκ.le ht).1
  have hC : 0 ≤ Ω * |CQ 1 0| * r^2 * (r/μ)^(p-1) := by positivity
  refine (material_bound hA hs (uniqueDiffOn_Iic 0) ht hP hC hp he z).trans_eq ?_
  ring

theorem sheet_periodic (A : Admissible ε (Set.Iic 0) (signedDensity φ) (motion p Z L κ))
    (hκ : 0 < κ) (t Y : ℝ) :
    Function.Periodic (fun X => sheet φ p Z L κ t (X,Y)) (2*Real.pi/κ) := by
  apply A.horizontal (lam := fun _ => κ) (t := t) (L := 2*Real.pi/κ) _ Y
  intro y _ x
  change displacement p Z (carrierAmplitude L κ t) (x + κ * (2*Real.pi/κ),y) = _
  rw [mul_div_cancel₀ _ hκ.ne']
  exact congrArg Complex.re (polynomial_periodic p Z (carrierAmplitude L κ t) y x)

def accurate (α ε κ L C : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) : Prop :=
  Admissible ε (Set.Iic 0) (signedDensity φ) (motion p Z L κ) ∧
  GraphLevel.Identity (Set.Iic 0) ε φ (fun _ => κ) (motion p Z L κ) (uncut α)
    (sheet φ p Z L κ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry (sheet φ p Z L κ)) (Set.Iic 0 ×ˢ Set.univ) ∧
  ∀ t ≤ 0, Function.Even (sheet φ p Z L κ t) ∧
    (∀ Y, Function.Periodic (fun X => sheet φ p Z L κ t (X,Y)) (2*Real.pi/κ)) ∧
    ∀ z : Point,
      let r := carrierAmplitude L κ t
      |materialError (uncut α) (Set.Iic 0) (sheet φ p Z L κ) t z| ≤
        C * r^2 * (r/L^(-40:ℝ))^(p-1)

theorem physical_wave (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (Ω c C : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ 0 ≤ C ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∃ (κ : ℝ) (f : ℝ → ℂ) (Z : Coeff),
        WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z ∧
        accurate α ε κ L C φ p Z ∧
        ∀ t ≤ 0, ∀ y ∈ Band.I ε,
          let r := carrierAmplitude L κ t
          displacement p Z r (0,y) ≤ -(c*r) ∧ -(c*r) < 0 ∧
          deriv (alongGraph α κ φ p Z r y) 0 ≤ -(κ * L^(-40:ℝ) * c * r) ∧
          -(κ * L^(-40:ℝ) * c * r) < 0 := by
  have hprob := h.probability
  obtain ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,hW⟩ := moving_wave s h hp hB hρ
  obtain ⟨P,hp'⟩ := GraphKernel.signed_profile h
  have hP := hp'.nonneg
  have hb (y : ℝ) (_ : y ∈ bands ε) : |signedDensity φ y| ≤ P := by
    simpa using hp'.bound y
  refine ⟨Ω,c,Ω * |CQ 1 0| * (2*P),D,C₂,C₁,CQ,hΩ,hc,by positivity,hD,?_⟩
  filter_upwards [hW,power_small (waveTraceCost p 1 D)
    (by norm_num : (-78:ℝ) < 0) (by norm_num : (0:ℝ) < 1/16)] with L hL hu
  rw [Real.rpow_zero,mul_one] at hu
  obtain ⟨κ,f,Z,w,hw⟩ := hL.2
  have hκ := w.2.1
  obtain ⟨H,hS,hE⟩ := w.sheet_identity hD hL.1 hu
  have hA := (w.admissible hD hL.1 hu).1
  refine ⟨hL.1,κ,f,Z,w,⟨hA,H,hS,fun t ht =>
    ⟨hE t ht,sheet_periodic hA hκ t,w.material_error hD hρ hB hL.1 hu hP hb ht⟩⟩,?_⟩
  exact fun t ht => hw _ (amplitude_bounds hL.1 hκ.le ht)

end GsqgSingular.Carrier
