/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierAdvection

@[expose] public section

/-!
# A relative error at arbitrary algebraic order

For these approximate scalars the true advection does not vanish. One
can bound the material derivative everywhere by an arbitrarily high
inverse power of the scale times the advection at a selected level.
This is a statement on the horizontally periodic plane.
-/

noncomputable section
namespace GsqgSingular.Carrier

open GraphLevel Filter PacketBudget
open scoped ContDiff

variable {α ε R ρ B L Ω c κ r t C K A E μ η : ℝ}
    {φ : ℝ → ℝ} {h : Band.Bump ε φ} {p : ℕ}
    {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {f : ℝ → ℂ} {Z : Coeff}

theorem relative_algebra (hp : 1 ≤ p) (hr : 0 < r) (hμ : 0 < μ)
    (hη : 0 ≤ η) (hE : |E| ≤ C*r^2*(r/μ)^(p-1))
    (hA : K*μ*r ≤ A) (hc : C*(r/μ)^p ≤ η*K) :
    |E| ≤ η*A := by
  have he : (r/μ)^p = (r/μ)^(p-1)*(r/μ) := by
    rw [←pow_succ,Nat.sub_add_cancel hp]
  refine hE.trans ?_
  calc
    _ = C*(r/μ)^p * (μ*r) := by
      rw [he]
      field_simp
    _ ≤ η*K * (μ*r) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = η * (K*μ*r) := by ring
    _ ≤ η*A := mul_le_mul_of_nonneg_left hA hη

theorem relative_threshold (hp : 1 ≤ p) (hC : 0 ≤ C) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, 1 < L ∧ L^(-(p:ℝ)) < 1 ∧
      ∀ r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ)),
        C*(r/L^(-40:ℝ))^p ≤ L^(-(p:ℝ))*K := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from hp)
  filter_upwards [eventually_gt_atTop 1,
    power_small C (show (-38:ℝ)*(p:ℝ) < -(p:ℝ) by linarith) hK] with L hL hB
  have hl := zero_lt_one.trans hL
  rw [Real.rpow_mul hl.le,Real.rpow_natCast,mul_comm K] at hB
  refine ⟨hL,Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos h),?_⟩
  intro r hr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hr.1.le (Real.rpow_pos_of_pos hl _).le) (ratio_bound hL.le hr.2).1 p)
      hC).trans hB

def centralLevel (p : ℕ) (Z : Coeff) (L κ t : ℝ) : Point :=
  (0,1 + displacement p Z (carrierAmplitude L κ t) (0,1))

def advection (α : ℝ) (θ : Field) (z : Point) :=
  fderiv ℝ θ z (velocity (uncut α) θ z)

def Relative (α L : ℝ) (p : ℕ) (θ : Path) (z : ℝ → Point) : Prop :=
  ∀ t ≤ 0,
    0 < advection α (θ t) (z t) ∧
    derivWithin (fun s => θ s (z t)) (Set.Iic 0) t < 0 ∧
    ∀ q : Point, |materialError (uncut α) (Set.Iic 0) θ t q| ≤
      L^(-(p:ℝ))*advection α (θ t) (z t)

theorem WaveAt.relative (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hp : 1 ≤ p) (hL : 1 < L) (hL' : L^(-(p:ℝ)) < 1)
    (H : accurate α ε κ L C φ p Z)
    (hs : ∀ r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ)),
        C*(r/L^(-40:ℝ))^p ≤ L^(-(p:ℝ))*K)
    (hK : K ≤ κ*c*(φ 1 ^ 2 / 2))
    (hv : ∀ t ≤ 0, ∀ y ∈ Band.I ε,
      let r := carrierAmplitude L κ t
      deriv (alongGraph α κ φ p Z r y) 0 ≤ -(κ*L^(-40:ℝ)*c*r) ∧
      -(κ*L^(-40:ℝ)*c*r) < 0) :
    Relative α L p (sheet φ p Z L κ) (centralLevel p Z L κ) := by
  have hprob := h.probability
  obtain ⟨_,hκ,_,ht,_,_⟩ := w
  have hl := zero_lt_one.trans hL
  intro t ht'
  let r := carrierAmplitude L κ t
  let θ := sheet φ p Z L κ
  let z := centralLevel p Z L κ t
  have hr := amplitude_bounds hL.le hκ.le ht'
  have he := H.advection h ht' (hv t ht')
  have hA : 0 < advection α (θ t) z := he.1.trans_le he.2
  have hA' : K*L^(-40:ℝ)*r ≤ advection α (θ t) z := by
    calc
      _ ≤ κ*c*(φ 1 ^ 2 / 2)*L^(-40:ℝ)*r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK ht.small.1.le) hr.1.le
      _ = κ*L^(-40:ℝ)*c*r*(φ 1 ^ 2 / 2) := by ring
      _ ≤ _ := he.2
  have hb (q : Point) : |materialError (uncut α) (Set.Iic 0) θ t q| ≤
      L^(-(p:ℝ))*advection α (θ t) z :=
    relative_algebra hp hr.1 ht.small.1 (Real.rpow_pos_of_pos hl _).le
      ((H.2.2.2 t ht').2.2 q) hA' (hs r hr)
  refine ⟨hA,?_,hb⟩
  have hn := ((le_abs_self _).trans (hb z)).trans_lt (mul_lt_of_lt_one_left hA hL')
  change derivWithin (fun s => θ s z) (Set.Iic 0) t + advection α (θ t) z <
    advection α (θ t) z at hn
  change derivWithin (fun s => θ s z) (Set.Iic 0) t < 0
  linarith only [hn]

theorem relative_waves (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (Ω c C : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ 0 ≤ C ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 < L ∧ ∃ (κ : ℝ) (f : ℝ → ℂ) (Z : Coeff),
        WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z ∧
        accurate α ε κ L C φ p Z ∧
        Relative α L p (sheet φ p Z L κ) (centralLevel p Z L κ) := by
  have hprob := h.probability
  obtain ⟨Ω,c,C,D,C₂,C₁,CQ,hΩ,hc,hC,hD,hW⟩ := physical_wave s h hp hB hρ
  let k := Band.kc (Band.density φ) (α-1) 0
  have hk : 0 < k := Band.kc_pos s h.profile le_rfl (Band.Bstar_pos s h.profile)
  let K := 3 / 4 * k * c * (φ 1 ^ 2 / 2)
  have he : 0 < ε := (region_of_scales s h («ω» := 1) zero_le_one).small
  have hφ : 0 < φ 1 ^ 2 := sq_pos_of_ne_zero ((h.active 1).mpr (by simpa using he))
  have hK : 0 < K := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 3/4) hk) hc)
    (half_pos hφ)
  refine ⟨Ω,c,C,D,C₂,C₁,CQ,hΩ,hc,hC,hD,?_⟩
  filter_upwards [hW,relative_threshold hp hC hK] with L hL hs
  obtain ⟨κ,f,Z,w,H,hv⟩ := hL.2
  have hκ := w.2.2.2.1.lower
  have hK' : K ≤ κ*c*(φ 1 ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hc.le) (half_pos hφ).le
  exact ⟨hs.1,κ,f,Z,w,H,w.relative hp hs.1 hs.2.1 H hs.2.2 hK'
    (fun t ht y hy => (hv t ht y hy).2.2)⟩

/-- A genuine smooth, nonstationary planar profile for every exponent
and every algebraic order of accuracy. The time derivative at the
selected point is Eulerian, with the spatial point held fixed. -/
theorem approximate_plane (ha : 1 < α) (hb : α < 2) (hp : 1 ≤ p) :
    ∀ᶠ L : ℝ in atTop, 1 < L ∧
      ∃ (T : ℝ) (θ : Path), 0 < T ∧
        ContDiffOn ℝ ∞ (Function.uncurry θ) (Set.Iic 0 ×ˢ Set.univ) ∧
        ∀ t ≤ 0, Function.Even (θ t) ∧
          (∀ Y, Function.Periodic (fun X => θ t (X,Y)) T) ∧
          (∀ q : Point, θ t q ∈ Set.Icc (0:ℝ) 1) ∧
          (∀ q : Point, |q.2| ≤ 3/4 → θ t q = 1) ∧
          (∀ q : Point, 5/4 ≤ |q.2| → θ t q = 0) ∧
          ContDiff ℝ 1 (potential (uncut α) (θ t)) ∧
          ∃ z : Point, 0 < advection α (θ t) z ∧
            derivWithin (fun s => θ s z) (Set.Iic 0) t < 0 ∧
            ∀ q : Point, |materialError (uncut α) (Set.Iic 0) θ t q| ≤
              L^(-(p:ℝ))*advection α (θ t) z := by
  obtain ⟨R,ε,φ,h,s,_⟩ := wave_all ha hb
  have hprob := h.probability
  obtain ⟨Ω,c,C,D,C₂,C₁,CQ,_,_,_,_,hw⟩ := relative_waves s h hp
    (B := 1) (ρ := 0) le_rfl le_rfl
  filter_upwards [hw] with L hL
  obtain ⟨κ,f,Z,w,H,hR⟩ := hL.2
  have hκ := w.2.1
  obtain ⟨_,hs,hθ,hp'⟩ := H
  refine ⟨hL.1,2*Real.pi/κ,sheet φ p Z L κ,by positivity,hθ,?_⟩
  intro t ht
  exact ⟨(hp' t ht).1,(hp' t ht).2.1,hs.range t ht,hs.plateau t ht,hs.exterior t ht,
    hs.potential_C1 t ht,centralLevel p Z L κ t,hR t ht⟩

end GsqgSingular.Carrier
