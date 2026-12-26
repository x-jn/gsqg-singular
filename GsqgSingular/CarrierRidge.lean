/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierRelative

@[expose] public section

/-!
# Relative transport error on all levels of the upper band

The comparison is pointwise. In particular, the material error
vanishes on a band edge even when both velocities approach nonzero
values. The proof never divides by the density or its derivative.
-/

noncomputable section
namespace GsqgSingular.Carrier

open GraphLevel Filter PacketBudget

variable {α ε R ρ B L Ω c κ r C K t y : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {Z : Coeff} {f : ℝ → ℂ}

theorem edge_comparison {a u v s g η T : ℝ}
    (hu : 0 < 1+u) (he : (1+u)*s = -a^2)
    (hv : v < 0) (hg : |g| ≤ η * (-v)) (hη : η < 1)
    (hT : T + v*s = g*s) :
    0 ≤ v*s ∧ |g*s| ≤ η * (v*s) ∧
      (0 < v*s ↔ a ≠ 0) ∧ (T < 0 ↔ a ≠ 0) := by
  have hs : s ≤ 0 := by
    apply (mul_le_mul_iff_right₀ hu).mp
    rw [he,mul_zero]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hx : 0 ≤ v*s := mul_nonneg_of_nonpos_of_nonpos hv.le hs
  have hz : |g*s| ≤ η * (v*s) := by
    rw [abs_mul,abs_of_nonpos hs]
    exact (mul_le_mul_of_nonneg_right hg (neg_nonneg.mpr hs)).trans_eq (by ring)
  have ha : 0 < v*s ↔ a ≠ 0 := by
    constructor
    · intro h h₀
      rw [h₀,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero] at he
      have : s = 0 := (mul_eq_zero.mp he).resolve_left hu.ne'
      simp [this] at h
    intro h
    have hs' : s < 0 := by
      apply (mul_lt_mul_iff_right₀ hu).mp
      rw [he,mul_zero]
      exact neg_neg_of_pos (sq_pos_of_ne_zero h)
    exact mul_pos_of_neg_of_neg hv hs'
  refine ⟨hx,hz,ha,?_⟩
  rw [←ha]
  constructor
  · intro hneg
    by_contra! hzero
    rw [le_antisymm hzero hx,mul_zero] at hz
    linarith only [hneg,hT,hx,hzero,(abs_le.mp hz).1]
  intro hp
  have hc := ((le_abs_self _).trans hz).trans_lt (mul_lt_of_lt_one_left hp hη)
  linarith only [hc,hT]

def upperPoint (p : ℕ) (Z : Coeff) (L κ t y : ℝ) : Point :=
  (0,y + displacement p Z (carrierAmplitude L κ t) (0,y))

def Ridge (α ε κ L : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) : Prop :=
  ∀ t ≤ 0, ∀ y ∈ Band.I ε,
    let z := upperPoint p Z L κ t y
    let θ := sheet φ p Z L κ
    let A := advection α (θ t) z
    0 ≤ A ∧ |materialError (uncut α) (Set.Iic 0) θ t z| ≤ L^(-(p:ℝ))*A ∧
      (0 < A ↔ |y-1| < ε) ∧
      (derivWithin (fun s => θ s z) (Set.Iic 0) t < 0 ↔ |y-1| < ε)

theorem WaveAt.ridge (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hp : 1 ≤ p) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hL : 1 < L) (hL' : L^(-(p:ℝ)) < 1)
    (H : accurate α ε κ L C φ p Z)
    (hs : ∀ r ∈ Set.Ioc (0:ℝ) (L^(-78:ℝ)),
        Ω * |CQ 1 0| * (r/L^(-40:ℝ))^p ≤ L^(-(p:ℝ))*K)
    (hK : K ≤ κ*c)
    (hv : ∀ t ≤ 0, ∀ y ∈ Band.I ε,
      let r := carrierAmplitude L κ t
      deriv (alongGraph α κ φ p Z r y) 0 ≤ -(κ*L^(-40:ℝ)*c*r) ∧
      -(κ*L^(-40:ℝ)*c*r) < 0) :
    Ridge α ε κ L φ p Z := by
  have hprob := h.probability
  intro t ht y hy z θ A
  let G := motion p Z L κ
  let r := carrierAmplitude L κ t
  let μ := L^(-40:ℝ)
  let z' : Point := (0,y + G ((t,κ*0),y))
  let D₀ := fderivWithin ℝ (W (signedDensity φ) (fun _ => κ) G)
    (cylinder (Set.Iic 0)) ((t,0),z'.2)
  let F := fderivWithin ℝ G (shape (Set.Iic 0) (bands ε)) ((t,κ*0),y)
  let v := deriv (alongGraph α κ φ p Z r y) 0
  let g := v - F ((1,0),0)
  let η := L^(-(p:ℝ))
  let d := D₀ ((0,0),1)
  let u := F ((0,0),1)
  let T := derivWithin (fun s => θ s z') (Set.Iic 0) t
  have hκ := w.2.1
  have hμ : 0 < μ := w.2.2.2.1.small.1
  have hr := amplitude_bounds hL.le hκ.le ht
  have ha := H.1
  have h₁ : y ∈ bands ε := Or.inl hy
  have ht' : t ∈ Set.Iic (0:ℝ) := ht
  have hv' : v < 0 := (hv t ht y hy).1.trans_lt (hv t ht y hy).2
  have hb : K*μ*r ≤ -v := by
    have hv₀ : v ≤ -(κ*μ*c*r) := (hv t ht y hy).1
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hμ.le) hr.1.le).trans (by linarith only [hv₀])
  have hg : |g| ≤ η * (-v) :=
    relative_algebra hp hr.1 hμ (Real.rpow_pos_of_pos (zero_lt_one.trans hL) _).le
      (w.normal_error hρ hB hL.le ht 0 y h₁) hb (hs r hr)
  have hz : z = z' := by unfold z'; rw [mul_zero]; rfl
  have hs' : advection α (θ t) z' = v*d :=
    advection_on_sheet ha H.2.1 (uniqueDiffOn_Iic 0) ht' h₁ 0
  have hu : 0 < 1+u := by
    have h' := ha.slope ((t,κ*0),y) ⟨⟨ht',trivial⟩,h₁⟩
    change ‖u‖ ≤ 1/16 at h'
    rw [Real.norm_eq_abs] at h'
    linarith only [(abs_le.mp h').1]
  have he : materialError (uncut α) (Set.Iic 0) θ t z' = g*d ∧ (1+u)*d = -signedDensity φ y :=
    material_on_sheet ha H.2.1 (uniqueDiffOn_Iic 0) ht' h₁ 0
  have hD : (1+u)*d = -φ y ^ 2 := by
    have hy' : -y ≤ 0 := by linarith only [hy.1,ha.narrow]
    simpa [signedDensity,h.left_zero ha.narrow hy'] using he.2
  have hT : T + v*d = g*d := by
    rw [←hs']
    exact he.1
  unfold A
  rw [hz,hs',he.1,←h.active]
  exact edge_comparison hu hD hv' hg hL' hT

/-- The two relative estimates hold simultaneously. The global norm
uses the active central level. The pointwise estimate covers all levels,
including both endpoints where the advection itself vanishes. -/
theorem ridge_waves (s : Band.Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (Ω c C : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ 0 ≤ C ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 < L ∧ ∃ (κ : ℝ) (f : ℝ → ℂ) (Z : Coeff),
        WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z ∧
        accurate α ε κ L C φ p Z ∧
        Relative α L p (sheet φ p Z L κ) (centralLevel p Z L κ) ∧ Ridge α ε κ L φ p Z := by
  have hprob := h.probability
  obtain ⟨Ω,c,C,D,C₂,C₁,CQ,hΩ,hc,hC,hD,hW⟩ := physical_wave s h hp hB hρ
  let k := Band.kc (Band.density φ) (α-1) 0
  have hk : 0 < k := Band.kc_pos s h.profile le_rfl (Band.Bstar_pos s h.profile)
  let K := 3 / 4 * k * c
  have he : 0 < ε := (region_of_scales s h («ω» := 1) zero_le_one).small
  have hφ : 0 < φ 1 ^ 2 := sq_pos_of_ne_zero ((h.active 1).mpr (by simpa using he))
  have hK : 0 < K := mul_pos (mul_pos (by norm_num : (0:ℝ) < 3/4) hk) hc
  refine ⟨Ω,c,C,D,C₂,C₁,CQ,hΩ,hc,hC,hD,?_⟩
  filter_upwards [hW,relative_threshold hp hC (mul_pos hK (half_pos hφ)),
    relative_threshold hp (show 0 ≤ Ω*|CQ 1 0| by positivity) hK] with L hL ht hs
  obtain ⟨κ,f,Z,w,H,hv⟩ := hL.2
  have hK' : K ≤ κ*c := mul_le_mul_of_nonneg_right w.2.2.2.1.lower hc.le
  exact ⟨hs.1,κ,f,Z,w,H,w.relative hp ht.1 ht.2.1 H ht.2.2
    (mul_le_mul_of_nonneg_right hK' (half_pos hφ).le) (fun t h y hy => (hv t h y hy).2.2),
    w.ridge hp hρ hB hs.1 hs.2.1 H hs.2.2 hK' (fun t h y hy => (hv t h y hy).2.2)⟩

end GsqgSingular.Carrier
