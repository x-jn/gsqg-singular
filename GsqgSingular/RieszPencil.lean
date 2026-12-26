/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszQuadratic

@[expose] public section

/-!
# Stability of the unique growing branch under a symmetric correction

The coercivity of the odd block, the rank-one bound and the negative
trial direction have distinct error budgets. This specializes the
Hilbert pencil of BandMode to the perturbations arising from images.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Riesz
open Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ → ℝ} {E J : ℝ × ℝ → ℝ}
  {b q R ε k : ℝ}

def corrected (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k η : ℝ) (V : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (x y : Space ν) :=
  weak ν q k 0 η x y + extra V E x y

def correctedMode (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k : ℝ) (V : ℝ → ℝ)
    (E J : ℝ × ℝ → ℝ) (a : ℝ) (x y : Space ν) : Prop :=
  (∀ z, corrected ν q k 0 V E y z = a * ⟪x,z⟫_ℝ) ∧
  (∀ z, corrected ν q k 2 V J x z = -a * ⟪y,z⟫_ℝ)

def SimpleGrowth (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : ℝ → Space ν → Space ν → Prop) : Prop :=
  ∃ a x y, 0 < a ∧ ⟪Band.e ν,x⟫_ℝ = 1 ∧ P a x y ∧
    ∀ d u v, 0 < d → u ≠ 0 → P d u v →
      d = a ∧ u = ⟪Band.e ν,u⟫_ℝ • x ∧ v = ⟪Band.e ν,u⟫_ℝ • y

theorem Small.corrected_form (H : Small ν V E b) (s : Scales q R ε) (p : Profile ε ν)
    (k η : ℝ) :
    ∃ A : Hilbert.Bilin (Space ν), Hilbert.Symm A ∧
      (∀ x y, A x y = corrected ν q k η V E x y) ∧
      ∀ x : Space ν, |A x x - form ν q k 0 η x| ≤ 2*b*‖x‖^2 := by
  obtain ⟨A,hA,ha⟩ := form_bilinear s p k 0 η
  obtain ⟨T,hT,ht⟩ := H.extra_form
  have he (x y : Space ν) : (A+T) x y = A x y + T x y := rfl
  refine ⟨A+T,fun x y => by rw [he,he,hA x y,hT x y],fun x y => ?_,fun x => ?_⟩
  · rw [he,corrected,weak_eq hA ha,ht]
  rw [he,ha,ht,add_sub_cancel_left]
  exact H.extra_diag x

theorem small_growth_rates {b' : ℝ} (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hb : k < kc ν q 0) (H : Small ν V E b') (G : Small ν V J b)
    (h₁ : 2*b' < Klo q R k 0) (h₂ : 2*b < d q) (h₃ : 2*b < -m ν q k 0) :
    SimpleGrowth ν (correctedMode ν q k V E J) ∧
    ∀ a x y, 0 < a → x ≠ 0 → correctedMode ν q k V E J a x y →
      (-m ν q k 0-2*b)*(Klo q R k 0-2*b') ≤ a^2 ∧
        a^2 ≤ gap q R * (Khi q k 0 + 2*b') := by
  have hkR : k ∈ Icc 0 R := ⟨hk.le,(hb.trans (kc_lt s p le_rfl)).le⟩
  obtain ⟨K₁,hK,hk₁,hk₂⟩ := H.corrected_form s p k 0
  obtain ⟨A,hs,hA,hA'⟩ := G.corrected_form s p k 2
  have hc : IsCoercive K₁ := by
    refine ⟨Klo q R k 0-2*b',sub_pos.mpr h₁,fun x => ?_⟩
    have h₀ := K_coercive s p (Lp.memLp x) hkR (le_refl 0)
    rw [mass_space,K] at h₀
    linarith only [h₀,(abs_le.mp (hk₂ x)).1]
  have hgap (x : Space ν) :
      (d q-2*b) * ‖x‖^2 ≤ A x x + gap q R * ⟪Band.e ν,x⟫_ℝ^2 := by
    have h₀ := D_gap s p (Lp.memLp x) hkR (le_refl 0)
    rw [variance,mean_space,mass_space,D] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖x‖),
      (abs_le.mp (hA' x)).1]
  have hneg : ∃ x, A x x < 0 := by
    have hd := d_pos s.exponent
    obtain ⟨u,hu,_,hmin⟩ := minimum s p hkR
      (show (0:ℝ) ∈ Icc 0 (4 * d q) from ⟨le_rfl,by positivity⟩)
    have hn : u ≠ 0 := fun h => by simp [h] at hu
    have he := (hmin u).mpr (by rw [hu,one_smul])
    rw [D] at he
    exact ⟨u,by linarith only [he,(abs_le.mp (hA' u)).2,
      mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos (norm_pos_iff.mpr hn))]⟩
  have hi := Hilbert.invForm_coercive hc
  have hi' := Hilbert.invForm_symm hK hc
  obtain ⟨t,v,ht,hv,hn,hz,hu⟩ := Hilbert.pencil_minimum hs hi' hi hneg s.gap_pos
    (sub_pos.mpr h₂) hgap
  have he : v ≠ 0 := fun h => by simp [h] at hv
  have hiff (a : ℝ) (x y : Space ν) :
      correctedMode ν q k V E J a x y ↔ y = a • Hilbert.invVec hc x ∧
        ∀ z, Hilbert.shift A (Hilbert.invForm hc) (a^2) x z = 0 := by
    simp_rw [correctedMode,← hk₁,← hA]
    exact Hilbert.eigen_iff hc
  constructor
  case right =>
    intro a x y _ hx hm
    obtain ⟨_,hx'⟩ := (hiff a x y).mp hm
    rw [Hilbert.pencil_unique hs hi' hi (sub_pos.mpr h₂) hgap he hz hn
      (sq_nonneg a) hx hx']
    constructor
    · have hd := d_pos s.exponent
      obtain ⟨u,hu',_,hmin⟩ := minimum s p hkR
        (show (0:ℝ) ∈ Icc 0 (4*d q) from ⟨le_rfl,by positivity⟩)
      have hn' : u ≠ 0 := fun h => by simp [h] at hu'
      have hw := (hmin u).mpr (by rw [hu',one_smul])
      rw [D] at hw
      have hc' (w : Space ν) : (Klo q R k 0-2*b')*‖w‖^2 ≤ K₁ w w := by
        have h₀ := K_coercive s p (Lp.memLp w) hkR (le_refl 0)
        rw [mass_space,K] at h₀
        linarith only [h₀,(abs_le.mp (hk₂ w)).1]
      have hl := Hilbert.invForm_upper hc (sub_pos.mpr h₁) hc' u
      have hshift := hn u
      rw [Hilbert.shift_apply] at hshift
      have h₀ : (-m ν q k 0-2*b)*‖u‖^2 ≤ t*Hilbert.invForm hc u u := by
        linarith only [hshift,hw,(abs_le.mp (hA' u)).2]
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn'))
      linarith only [mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr h₁).le,
        mul_le_mul_of_nonneg_left hl ht.le]
    have hweight : 0 ≤ t*Hilbert.invForm hc v v :=
      mul_nonneg ht.le (Hilbert.coercive_nonneg hi v)
    have hcap : t*Hilbert.invForm hc v v ≤ gap q R := by
      have h₀ := hgap v
      rw [hv,one_pow,mul_one] at h₀
      have hz' := hz v
      rw [Hilbert.shift_apply] at hz'
      linarith only [h₀,hz',mul_nonneg (sub_pos.mpr h₂).le (sq_nonneg ‖v‖)]
    have he' : ‖Band.e ν‖^2 = 1 := by
      rw [← mass_space]
      refine Eq.trans ?_ (mass_one ν)
      exact integral_congr_ae ((e_ae ν).mono fun _ h => congrArg (· ^ 2) h)
    have hu' : K₁ (Band.e ν) (Band.e ν) ≤ Khi q k 0 + 2*b' := by
      have h₀ := (abs_le.mp (hk₂ (Band.e ν))).2
      rw [he',form_congr _ _ _ _ (e_ae ν)] at h₀
      have h₄ := K_constant_upper s p hk.le (le_refl 0)
      rw [K] at h₄
      linarith only [h₀,h₄]
    have h₀ := Hilbert.invForm_lower hK hc v (Band.e ν)
    rw [hv,one_pow] at h₀
    have hb' := (Hilbert.coercive_nonneg hc (Band.e ν)).trans hu'
    linarith only [mul_le_mul_of_nonneg_left h₀ ht.le,
      mul_le_mul_of_nonneg_left hu' hweight,mul_le_mul_of_nonneg_right hcap hb']
  refine ⟨√t,v,(√t) • Hilbert.invVec hc v,sqrt_pos.mpr ht,hv,?_,?_⟩
  · rw [hiff,sq_sqrt ht.le]
    exact ⟨rfl,hz⟩
  intro a x y ha hx hm
  obtain ⟨hy,hx'⟩ := (hiff a x y).mp hm
  have ht' := Hilbert.pencil_unique hs hi' hi (sub_pos.mpr h₂) hgap he hz hn
    (sq_nonneg a) hx hx'
  have ha' : a = √t := by rw [← ht',sqrt_sq ha.le]
  rw [ht'] at hx'
  have hv' := (hu x).mp (hx' x)
  refine ⟨ha',hv',?_⟩
  rw [hy,ha']
  conv_lhs => rw [hv']
  unfold Hilbert.invVec
  rw [map_smul,smul_comm]

theorem small_growth {b' : ℝ} (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hb : k < kc ν q 0) (H : Small ν V E b') (G : Small ν V J b)
    (h₁ : 2*b' < Klo q R k 0) (h₂ : 2*b < d q) (h₃ : 2*b < -m ν q k 0) :
    SimpleGrowth ν (correctedMode ν q k V E J) := by
  exact (small_growth_rates s p hk hb H G h₁ h₂ h₃).1

end GsqgSingular.Riesz
