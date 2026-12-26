/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileEstimate

@[expose] public section

/-!
# Physical price of the carrier and of the localized first mode

The global primitive costs forty powers of the large scale. In the
central box the cutoff is identically one in a neighborhood, so the
quadratic excess has only the two powers of the displacement.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.LateProfile.Lattice
open scoped LateGraph.Moving
open Horizontal Horizontal.Capped LateGraph
open GraphLevel (unique_bands)
open GraphLevel.Estimates (Bounded domain)
open StripTimes PacketBudget

variable {P : Moving} {G : Grid} {K e d R H a C l Δ : ℝ} {m : ℕ}

theorem freeze_slice {s : P.Time} {U : Set ℝ} (hs : s.val ∈ U)
    (u : P.Paths G K (VerticalJet.domain e) m) :
    ‖freeze s u‖ ≤ P.sliceMass U u := by
  refine hasSum_le ?_ (hasSum_weight (freeze s u)) (P.slice_summable U u).hasSum
  intro j
  simp only [freeze,Capped.Finite.coefficient]
  apply le_trans _ ((P.slice_bounds U K (G.freq j) (coeff u j)).2.2 s hs)
  refine Weights.envelope_le _ _ _ (P.work_nonneg ..) fun t => ?_
  rw [factor_eq]
  exact le_rfl

theorem slice_value {s : P.Time} {U : Set ℝ} (hs : s.val ∈ U)
    (he : 0 < e) (he' : e ≤ 1/10)
    {u : P.Paths G K (VerticalJet.domain e) m} (h : P.sliceMass U u ≤ C) :
    Bounded (domain e) m (2^m*P.allowance s*C) (field u s) := by
  apply ((realizes_field u s).freeze.bound he he' rfl).enlarge
  exact mul_le_mul_of_nonneg_left ((freeze_slice hs u).trans h)
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2^m) (P.allowance_pos s).le)

def seedPrice (m : ℕ) (C H : ℝ) := (2^m*C+C)*H^m + C*H + 2

theorem seedPrice_one (hC : 0 ≤ C) (hH : 1 ≤ H) (m : ℕ) : 1 ≤ seedPrice m C H := by
  have h₀ := zero_le_one.trans hH
  unfold seedPrice
  linarith only [show (0:ℝ) ≤ (2^m*C+C)*H^m by positivity,mul_nonneg hC h₀]

theorem quadratic_small {L r : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ L^(-78:ℝ)) :
    L^40*r^2 ≤ r ∧ L^2*r^2 ≤ L^(-76:ℝ)*r := by
  have hl := zero_lt_one.trans_le hL
  have hq (i : ℕ) : L^i*r^2 ≤ L^((i:ℝ)+(-78:ℝ))*r := by
    rw [Real.rpow_add hl,Real.rpow_natCast,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (pow_nonneg hl.le _)) hr
  have h₂ := hq 2
  have h₄ := hq 40
  rw [show ((2:ℕ):ℝ) + (-78:ℝ) = -76 by norm_num] at h₂
  rw [show ((40:ℕ):ℝ) + (-78:ℝ) = -38 by norm_num] at h₄
  exact ⟨h₄.trans (mul_le_of_le_one_left hr
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))),h₂⟩

theorem precursor_seed (hd : 0 < d) (hC : 0 ≤ C) (i b m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.r₀ ≤ 1 → d*nextScale l ≤ P.h*P.S →
      ∀ s : P.Time, s.val ≤ -P.S →
      (2^m*P.re*q l^i + C*P.r s)*(q l^b)^m ≤ epsilon l^3 := by
  filter_upwards [tendsto_q.eventually_ge_atTop (2^m+C),
    linear_decay hd ((1+i+b*m:ℕ):ℝ)] with l hQ he
  intro P hr hS s hs
  have hq := q_pos l
  have h₀ := P.re_pos
  have hx : P.re ≤ Real.exp (-d*nextScale l) := by
    change P.r₀ * Real.exp (P.h * -P.S) ≤ _
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hr).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_neg,neg_mul]
    exact neg_le_neg hS
  have hy : C*P.r s ≤ C*q l^i*P.re :=
    mul_le_mul (le_mul_of_one_le_right hC (one_le_pow₀ (q_ge_one l)))
      (P.r_mono hs) (P.r_pos s).le (by positivity)
  rw [Real.rpow_natCast,pow_add,pow_add,pow_one,pow_mul] at he
  calc
    _ ≤ (2^m*P.re*q l^i + C*q l^i*P.re)*(q l^b)^m :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hy) (by positivity)
    _ = ((2^m+C)*q l^i*(q l^b)^m)*P.re := by ring
    _ ≤ (q l*q l^i*(q l^b)^m)*Real.exp (-d*nextScale l) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ (by positivity)) (by positivity)) hx h₀.le (by positivity)
    _ ≤ _ := he

theorem global_seed {s : P.Time} {J : Set ℝ} {V : ℝ}
    {F : P.Paths G K (VerticalJet.domain e) m} {T f : Field}
    (he : 0 < e) (he' : e ≤ 1/10) (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hL : 1 ≤ nextScale l) (hr : P.r s ≤ start l)
    (hs : s.val ∈ J) (hF : P.sliceMass J F ≤ V)
    (hT : Bounded (domain e) m (C * nextScale l^40 * (P.r s)^2) T)
    (hf : EqOn f (fun z : Point => (field F s + T) (a*z.1,z.2)) (domain e)) :
    Bounded (domain e) m ((2^m*P.allowance s*V + C*P.r s)*H^m) f := by
  have h₀ := P.r_pos s
  have hv := P.allowance_pos s
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hT' := hT.enlarge (show C * nextScale l^40 * (P.r s)^2 ≤ C * P.r s from by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadratic_small hL h₀.le hr).1 hC)
  exact (stretch_bound he hH ha (by positivity)
    (Primitive.add_bound hu (slice_value hs he he' hF) hT')).congr hf

theorem center_seed {s : P.Time}
    {T f w F : Field}
    (he : 0 < e) (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hC : 0 ≤ C) (hL : 1 ≤ nextScale l) (hr : P.r s ≤ start l)
    (hQ : C * q l ^ (-(1/4):ℝ) ≤ nextScale l ^ (-76:ℝ))
    (hΔ : |a| * R < Δ)
    (hF : Bounded (domain e) m (C * q l ^ (-(1/4):ℝ)*P.r s) (F-w))
    (hT : Bounded (domain e) m (C * nextScale l^2 * (P.r s)^2) T)
    (hf : ∀ z : Point, z ∈ domain e → |a*z.1| ≤ Δ → f z = F z + T (a*z.1,z.2)) :
    AtCenter e m R (seedPrice m C H * nextScale l ^ (-76:ℝ)*P.r s) (f-w) := by
  have h₀ := P.r_pos s
  have hh := zero_le_one.trans hH
  have hl := zero_lt_one.trans_le hL
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hT' := hT.enlarge (show C * nextScale l^2 * (P.r s)^2 ≤
      C * (nextScale l ^ (-76:ℝ)*P.r s) from by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadratic_small hL h₀.le hr).2 hC)
  have hT₁ := stretch_bound he hH ha
    (show 0 ≤ C * (nextScale l ^ (-76:ℝ)*P.r s) by positivity) hT'
  have hG := Primitive.add_bound hu (hF.enlarge
    (mul_le_mul_of_nonneg_right hQ h₀.le)) hT₁
  refine AtCenter.congr_on_box hΔ ?_ (AtCenter.of_bounded (hG.enlarge ?_))
  · intro z hz hx
    simp only [Pi.sub_apply,Pi.add_apply,hf z hz hx]
    ring
  · have hp : 1+C*H^m ≤ seedPrice m C H := by
      unfold seedPrice
      linarith only [show (0:ℝ) ≤ 2^m*C*H^m by positivity,
        show (0:ℝ) ≤ C*H by positivity]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
      (Real.rpow_pos_of_pos hl (-76)).le) h₀.le]

theorem seed_bounds (hd : 0 < d) (hC : 0 < C) (hH : 1 ≤ H) (i b m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {e K a R Δ : ℝ} {G : Grid} {P : Moving} {s : P.Time}
      {V : P.Paths G K (VerticalJet.domain e) m} {f w F T Z : Field},
      0 < e → e ≤ 1/10 → P.r₀ = start l → d*nextScale l ≤ P.h*P.S →
      |a| ≤ q l^b → (-P.S ≤ s.val → |a| ≤ H) →
      P.sliceMass P.I V ≤ q l^i → P.sliceMass P.J V ≤ C →
      Bounded (domain e) m (C * nextScale l^40 * (P.r s)^2) T →
      EqOn f (fun z : Point => (field V s + T) (a*z.1,z.2)) (domain e) →
      (-P.S ≤ s.val → |a| * R < Δ) →
      (-P.S ≤ s.val → Bounded (domain e) m
        (C * q l ^ (-(1/4):ℝ)*P.r s) (F-w)) →
      Bounded (domain e) m (C * nextScale l^2 * (P.r s)^2) Z →
      (∀ z : Point, z ∈ domain e → |a*z.1| ≤ Δ → f z = F z + Z (a*z.1,z.2)) →
      SeedBounds e l (seedPrice m C H) R m P s f w := by
  filter_upwards [precursor_seed hd hC.le i b m,tendsto_next.eventually_ge_atTop 1,
    neg_power_small hC zero_lt_one (show (0:ℝ) < 1/4 by norm_num) 76] with l he hL hQ
  intro e K a R Δ G P s V f w F T Z he₀ he' h₀ hS ha ha' hI hJ hT hf hΔ hF hZ hz
  have hc₀ := P.r_pos s
  have hr : P.r s ≤ start l := by
    rw [← h₀]
    exact (P.r_mono s.property.2).trans (by simp [Moving.r,Propagator.amplitude])
  have hp : P.r₀ ≤ 1 := h₀.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hL
    (by norm_num : (-78:ℝ) ≤ 0))
  have hq := q_pos l
  constructor
  · intro hs
    apply (global_seed he₀ he' (one_le_pow₀ (q_ge_one l)) ha hC.le
      (pow_nonneg hq.le _) hL hr (show s.val ∈ P.I from ⟨s.property.1,hs⟩) hI hT hf).enlarge
    rw [P.allowance_early hs]
    exact (he P hp hS s hs).trans
      (le_mul_of_one_le_left (pow_nonneg (epsilon_pos l).le _) (seedPrice_one hC.le hH m))
  · intro hs
    rw [one_mul] at hQ
    refine ⟨?_,center_seed he₀ hH (ha' hs) hC.le hL hr hQ (hΔ hs) (hF hs) hZ hz⟩
    apply (global_seed he₀ he' hH (ha' hs) hC.le hC.le hL hr
      (show s.val ∈ P.J from ⟨hs,s.property.2⟩) hJ hT hf).enlarge
    rw [P.allowance_late hs,seedPrice]
    have hh := zero_le_one.trans hH
    linarith only [mul_nonneg (show 0 ≤ C*H+2 by positivity) hc₀.le]

end GsqgSingular.LateProfile.Lattice
