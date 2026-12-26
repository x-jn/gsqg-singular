/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzTangent
public import GsqgSingular.LateLipschitzShear
public import GsqgSingular.LateStartNorm

@[expose] public section

/-!
# Two time profiles in the shear product

The source norm includes the two closed slices separately. In each
summand of the full bilinear convolution the two inputs may have
different time profiles. The scalar multiplying the product is also
taken into account before the supremum.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator

variable {P : Moving} {G : Grid} {K ε α : ℝ} {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {E : Set ℝ} [CompactSpace E] {φ : ℝ → ℝ}
  {F J : P.Time → ℝ} {C D a b : ℝ}

def Sized (P : Moving) (F : P.Time → ℝ) (C : ℝ) (u : P.Paths G K E m) : Prop :=
  ∃ g : ℤ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧ (∑' i, g i) ≤ C ∧
    ∀ i (t : P.Time), multiplier P K (G.freq i) t * A 1 (G.freq i) (coeff u i t) ≤ F t * g i

variable {u v : P.Paths G K E m}

theorem Sized.nonneg (h : Sized P F C u) : 0 ≤ C := by
  obtain ⟨_,_,hg,ht,_⟩ := h
  exact (tsum_nonneg hg).trans ht

theorem Sized.mono (hu : Sized P F C u) (ht : ∀ t, F t ≤ J t) (hc : C ≤ D) :
    Sized P J D u := by
  obtain ⟨g,hs,hg,he,h⟩ := hu
  exact ⟨g,hs,hg,he.trans hc,fun i t =>
    (h i t).trans (mul_le_mul_of_nonneg_right (ht t) (hg i))⟩

theorem Sized.add (hu : Sized P F C u) (hv : Sized P F D v) :
    Sized P F (C+D) (u+v) := by
  obtain ⟨g,hs,hg,he,h⟩ := hu
  obtain ⟨q,hr,hq,hd,l⟩ := hv
  refine ⟨fun i => g i + q i,hs.add hr,fun i => add_nonneg (hg i) (hq i),?_,fun i t => ?_⟩
  · rw [hs.tsum_add hr]
    exact add_le_add he hd
  rw [coeff_add,add_apply,mul_add]
  exact (mul_le_mul_of_nonneg_left (A_add zero_le_one _ _ _) (multiplier_pos ..).le).trans
    ((mul_add ..).trans_le (add_le_add (h i t) (l i t)))

theorem sized_Z (P : Moving) (O : Observation E m H) (u : P.Paths G K E m) :
    Sized P (fun t => P.w m t) ((P.Z O).mass u) u :=
  ⟨_,(P.Z O).summable u,fun _ => (P.Z O).mode_nonneg ..,le_rfl,
    fun _ => free_full P O K _ _⟩

theorem scalar_place (σ : C(P.Time,ℂ)) (c : ℂ) (j : ℤ) (u : C(P.Time,Jet E m)) :
    c • (clock G (ENNReal.ofReal K) P.W E m σ).map (place G (ENNReal.ofReal K) P.W j u) =
      place G (ENNReal.ofReal K) P.W j (c • timeSymbol σ E m u) := by
  refine Capped.ext fun l => ContinuousMap.ext fun t => ?_
  rw [coeff_smul,smul_apply,clock_coeff,coeff_place,coeff_place]
  by_cases hl : l = j
  · rw [ite_eq_left hl,ite_eq_left hl]
    rfl
  · rw [ite_eq_right hl,ite_eq_right hl,zero_apply,smul_zero,smul_zero]

def productPrice (P : Moving) (m : ℕ) (a b : ℝ) :=
  (LateStart.outerCost m * b + P.D * a) * (2^(m+1)-1)

theorem productPrice_nonneg (P : Moving) (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ productPrice P m a b :=
  mul_nonneg (add_nonneg (mul_nonneg (LateStart.outerCost_pos _).le hb)
    (mul_nonneg P.Dpos.le ha)) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem mode_slices (P : Moving) (O : Observation E m H)
    (K k : ℝ) (u : C(P.Time,Jet E m)) {g : ℝ} (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I →
      multiplier P K k t * A 1 k (u t) ≤ a * P.allowance t * g)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J →
      multiplier P K k t * A 1 k (u t) ≤ P.r₀ * b * P.allowance t * g) :
    P.Ymode O K k u ≤ (LateStart.outerCost m * b + P.D * a) * g := by
  have hh {U : Set ℝ} {x : ℝ} (hx : 0 ≤ x)
      (h : ∀ t : P.Time, (t:ℝ) ∈ U →
      multiplier P K k t * A 1 k (u t) ≤ x * P.allowance t * g) :
      P.slice U K k u ≤ x * g := by
    apply P.slice_le (mul_nonneg hx hg)
    intro t ht
    rw [Moving.work,div_mul_eq_mul_div,div_le_iff₀ (P.allowance_pos _)]
    exact (h t ht).trans_eq (by ring)
  have hp := P.rpos
  refine (LateStart.price_mode P O K k u).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hh (mul_nonneg hp.le hb) hj)
      (mul_nonneg (inv_pos.mpr hp).le (LateStart.outerCost_pos _).le))
    (mul_le_mul_of_nonneg_left (hh ha hi) P.Dpos.le) |>.trans_eq ?_)
  field_simp

theorem pair_mode_at {c : ℂ} (hc : ‖c‖ ≤ 1) (B : C(P.Time,ℝ))
    (K k l : ℝ) (u v : C(P.Time,Jet E m)) {g q r : ℝ}
    (hg : 0 ≤ g) (hq : 0 ≤ q) (t : P.Time) (hF : 0 ≤ F t) (_hJ : 0 ≤ J t)
    (hu : multiplier P K k t * A 1 k (u t) ≤ F t * g)
    (hv : multiplier P K l t * A 1 l (v t) ≤ J t * q)
    (h : ‖B t‖ * F t * J t ≤ r * P.allowance t) :
    multiplier P K (k+l) t * A 1 (k+l)
        ((c • timeSymbol (negative B) E m (pathProd u v)) t) ≤
      r * P.allowance t * ((2^(m+1)-1) * (g*q)) := by
  have hm : multiplier P K (k+l) t ≤ multiplier P K k t * multiplier P K l t := by
    unfold multiplier
    rw [← Real.exp_add,← mul_add]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (height_add ..) (P.W.ρ_nonneg t))
  have hx := A_prod zero_le_one k l (u t) (v t)
  have hd : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have he : ‖negative B t‖ = ‖B t‖ := by
    change ‖-(B t:ℂ)‖ = ‖B t‖
    rw [norm_neg,Complex.norm_real]
  have h₁ := mul_le_mul hu hv
    (mul_nonneg (multiplier_pos ..).le (A_nonneg zero_le_one _ _)) (mul_nonneg hF hg)
  rw [smul_apply,timeSymbol_apply,A_smul,A_smul,he]
  have h₂ := (mul_le_of_le_one_left
    (mul_nonneg (norm_nonneg (B t)) (A_nonneg zero_le_one (k+l) (pathProd u v t))) hc).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  refine (mul_le_mul hm h₂ (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (A_nonneg zero_le_one _ _))) (mul_nonneg (multiplier_pos ..).le (multiplier_pos ..).le)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (norm_nonneg (B t)) hd)).trans ?_)
  · ring
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h
    (mul_nonneg hd (mul_nonneg hg hq)))

theorem pair_mode (O : Observation E m H) {c : ℂ} (hc : ‖c‖ ≤ 1) (B : C(P.Time,ℝ))
    (K k l : ℝ) (u v : C(P.Time,Jet E m)) {g q : ℝ}
    (hg : 0 ≤ g) (hq : 0 ≤ q) (hF : ∀ t, 0 ≤ F t) (hJ : ∀ t, 0 ≤ J t)
    (hu : ∀ t : P.Time, multiplier P K k t * A 1 k (u t) ≤ F t * g)
    (hv : ∀ t : P.Time, multiplier P K l t * A 1 l (v t) ≤ J t * q)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → ‖B t‖ * F t * J t ≤ a * P.allowance t)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → ‖B t‖ * F t * J t ≤ P.r₀ * b * P.allowance t) :
    P.Ymode O K (k+l) (c • timeSymbol (negative B) E m (pathProd u v)) ≤
      productPrice P m a b * (g*q) := by
  rw [productPrice,mul_assoc]
  exact mode_slices P O _ _ _ (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (mul_nonneg hg hq)) ha hb
    (fun t ht => pair_mode_at hc B K k l u v hg hq t (hF t) (hJ t) (hu t) (hv t) (hi t ht))
    (fun t ht => pair_mode_at hc B K k l u v hg hq t (hF t) (hJ t) (hu t) (hv t) (hj t ht))

theorem pair_price (O : Observation (domain ε) m H)
    (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    {c : ℂ} (hc : ‖c‖ ≤ 1) {u v : P.Paths G K (domain ε) m}
    (hu : Sized P F C u) (hv : Sized P J D v)
    (hF : ∀ t, 0 ≤ F t) (hJ : ∀ t, 0 ≤ J t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → ‖B t‖ * F t * J t ≤ a * P.allowance t)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → ‖B t‖ * F t * J t ≤ P.r₀ * b * P.allowance t) :
    P.Y O (c • bilinear w hr B u v) ≤ productPrice P m a b * (C*D) := by
  let M := YoungStrip.product G P.W m 1 (domain_geometry w.width w.thin).1
    (domain_geometry w.width w.thin).2 (allowance_one hr)
  let z : Fin 2 → P.Paths G K (domain ε) m := Fin.cons u (fun _ => v)
  let L := (clock G (ENNReal.ofReal K) P.W (domain ε) m (negative B)).map
  obtain ⟨g,hs,hg,he,h₁⟩ := hu
  obtain ⟨q,ht,hq,hd,h₂⟩ := hv
  have hh := marked_sum (n := 0) 0 (productPrice P m a b) hs.hasSum ht.hasSum
  simp only [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    Finset.prod_singleton,Nat.zero_add,pow_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul he hd (tsum_nonneg hq) ((tsum_nonneg hg).trans he))
    (productPrice_nonneg P m ha hb))
  refine FirstGraph.subadditive_hasSum (a := fun f => P.Y O f)
    (zero_Y P O G K) (P.Y_add O) (continuous_Y P O G K)
    ((c • L).hasSum (M.hasSum z)) hh ?_
  intro k
  change P.Y O (c • L (place G (ENNReal.ofReal K) P.W (∑ i, k i)
    (pathProd (coeff u (k 0)) (coeff v (k 1))))) ≤ _
  unfold L
  rw [scalar_place,place_Y,Grid.freq_sum,Fin.sum_univ_two]
  exact pair_mode O hc B K _ _ _ _ (hg (k 0)) (hq (k 1)) hF hJ (h₁ (k 0)) (h₂ (k 1))
    ha hb hi hj

end GsqgSingular.LateLipschitz
