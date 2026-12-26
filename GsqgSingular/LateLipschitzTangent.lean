/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzShift
public import GsqgSingular.LateIterationNorm
public import GsqgSingular.FirstGraphTangent
public import GsqgSingular.Horizontal.LatticeObservable

@[expose] public section

/-!
# Differentiated potential summed over the full lattice

The representative of a background includes its extra vertical jet.
Only the marked slot is tested by the actual graph norm. The order sum
uses the exact Fréchet derivative even for unsymmetrized coefficients.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator GraphKernel

variable {P : Moving} {G : Grid} {K ε : ℝ} {m n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {E : Set ℝ} [CompactSpace E]

theorem zero_mode (P : Moving) (O : Observation E m H) (K k : ℝ) :
    P.Ymode O K k 0 = 0 := by
  refine le_antisymm ((P.Ymode_upper ..).trans ?_) (P.Ymode_nonneg ..)
  simp [weight,Weights.envelope]

theorem zero_Y (P : Moving) (O : Observation E m H) (G : Grid) (K : ℝ) :
    P.Y O (0 : P.Paths G K E m) = 0 := by
  refine le_antisymm ((P.Y_upper ..).trans ?_) (P.Y_nonneg ..)
  rw [norm_zero,mul_zero]

theorem place_Y (P : Moving) (O : Observation E m H) (G : Grid)
    (K : ℝ) (j : ℤ) (u : C(P.Time,Jet E m)) :
    P.Y O (place G (ENNReal.ofReal K) P.W j u) = P.Ymode O K (G.freq j) u := by
  rw [Moving.Y,tsum_eq_single j]
  · rw [coeff_place,ite_eq_left rfl]
  · intro k hk
    rw [coeff_place,ite_eq_right hk,zero_mode]

theorem continuous_Y (P : Moving) (O : Observation E m H) (G : Grid) (K : ℝ) :
    Continuous (fun u : P.Paths G K E m => P.Y O u) := by
  have hd (u v : P.Paths G K E m) : P.Y O u - P.Y O v ≤ P.yCost m * ‖u-v‖ := by
    have h := P.Y_add O (u-v) v
    rw [sub_add_cancel] at h
    exact (sub_le_iff_le_add.mpr h).trans (P.Y_upper O _)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨P.yCost m,(P.yCost_pos m).le⟩) ?_).continuous
  intro u v
  rw [Real.dist_eq,dist_eq_norm]
  have h := hd v u
  rw [norm_sub_rev] at h
  change |P.Y O u - P.Y O v| ≤ P.yCost m * ‖u-v‖
  exact abs_le.mpr ⟨by linarith only [h],hd u v⟩

/-- Actual coefficient bounds on the background. The auxiliary jets need
not vary continuously in time. -/
def Charged (P : Moving) (ω : P.Time → ℝ) (x : P.Paths G K (domain ε) m)
    (g : ℤ → ℝ) : Prop :=
  Summable g ∧ (∀ j, 0 ≤ g j) ∧
  ∃ v : ℤ → P.Time → Jet (domain ε) (m+1), ∀ j (t : P.Time),
    coeff x j t = derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (v j t) ∧
    Charge P m t (G.freq j)
      (multiplier P K (G.freq j) t * high (ω t) (G.freq j) (v j t)) (g j)

theorem marked_sum (i : Fin (n+2)) (C : ℝ) {x g : ℤ → ℝ} {X A : ℝ}
    (hx : HasSum x X) (hg : HasSum g A) :
    HasSum (fun k : Fin (n+2) → ℤ => C * (x (k i) * ∏ l ∈ Finset.univ.erase i, g (k l)))
      (C * (X * A^(n+1))) := by
  let a := fun l : Fin (n+2) => if l = i then x else g
  have ha (l) : Summable (a l) := by
    unfold a
    split
    · exact hx.summable
    · exact hg.summable
  have h := convolutionMajor_sum C ha
  have hs : (∏ l, ∑' j, a l j) = X * A^(n+1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he (l : Fin (n+2)) (hl : l ∈ Finset.univ.erase i) : (∑' j, a l j) = A := by
      rw [show a l = g from ite_eq_right (Finset.mem_erase.mp hl).1]
      exact hg.tsum_eq
    rw [Finset.prod_congr rfl he,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    simp only [a,↓reduceIte,hx.tsum_eq,show n + 2 - 1 = n+1 by omega]
  rw [hs] at h
  refine h.congr_fun fun k => ?_
  rw [convolutionMajor,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine congrArg (C * ·) (congrArg₂ (· * ·) (by simp [a]) (Finset.prod_congr rfl ?_))
  intro l hl
  simp only [a,ite_eq_right (Finset.mem_erase.mp hl).1]

section Sum
variable (P : Moving) (O : Observation (domain ε) m H) (D : KernelData ε m)
  (W : Weights P.Time) (hw : ∀ t, W.w t ≤ 1)
  (back : Space G (ENNReal.ofReal K) W (domain ε) m →L[ℂ] P.Paths G K (domain ε) m)
  (hback : ∀ u j, coeff (back u) j = coeff u j)
  (hμ : 1/P.L^40 < 1/4) (hτ : ∀ x, ‖O.embed x‖ = tau D.q (value 0 x))
  {x z : Space G (ENNReal.ofReal K) W (domain ε) m} {g : ℤ → ℝ}

include hback in
theorem term_Y (j : ℤ) (u : C(P.Time,Jet (domain ε) m)) :
    P.Y O (back (place G (ENNReal.ofReal K) W j u)) =
      P.Ymode O K (G.freq j) u := by
  rw [← place_Y P O G]
  refine congrArg (P.Y O) (Capped.ext fun l => ?_)
  rw [hback,coeff_place,coeff_place]

include hback hμ hτ in
theorem insertion (hx : Charged P W.ω (back x) g) (z : Space G (ENNReal.ofReal K) W (domain ε) m)
    (i : Fin (n+2)) :
    P.Y O (back (((graph G W D hw).nonlinear (ENNReal.ofReal K)) (n+2)
      (Function.update (fun _ => x) i z))) ≤
      (price m / P.L * kernelPrice D (n+2) * growth P ^ n) *
        ((P.Z O).mass (back z) * (∑' j, g j)^(n+1)) := by
  obtain ⟨hs,hg,v,hv⟩ := hx
  let F := (graph G W D hw).family (n+1)
  let u := Function.update (fun _ : Fin (n+2) => x) i z
  let a := fun j => (P.Z O).mode K (G.freq j) (coeff (back z) j)
  have ha : HasSum a ((P.Z O).mass (back z)) := ((P.Z O).summable _).hasSum
  have hh := marked_sum i (price m / P.L * kernelPrice D (n+2) * growth P ^ n) ha hs.hasSum
  refine FirstGraph.subadditive_hasSum (a := fun f => P.Y O f)
    (zero_Y P O G K) (P.Y_add O) (continuous_Y P O G K) (back.hasSum (F.hasSum u)) hh ?_
  intro k
  change P.Y O (back (place G _ W (∑ l, k l) (F.symbol k (paths u k)))) ≤ _
  rw [term_Y P O W back hback,Grid.freq_sum]
  let w := fun l => v (k l)
  have hu (l : Fin (n+2)) (hl : l ≠ i) (t : P.Time) :
      paths u k l t = derivativeCLM _ (m+1) (show 0+m ≤ m+1 by omega) (w l t) := by
    rw [paths,show u l = x by unfold u; rw [Function.update_of_ne hl],← hback]
    exact (hv (k l) t).1
  have h := tuple_price P O D hμ hτ W K (fun l => G.freq (k l)) (paths u k)
    w i hu (fun l => g (k l)) (fun _ => hg _) (fun l _ t => (hv (k l) t).2)
    (by rw [Fintype.card_fin]; omega)
  have hz : paths u k i = coeff (back z) (k i) := by
    rw [paths,show u i = z by unfold u; rw [Function.update_self],hback]
  rw [Fintype.card_fin,show n+1+1-2=n by omega,hz] at h
  refine h.trans_eq ?_
  unfold a
  ring

end Sum

def seriesTerm (m n : ℕ) := ((n:ℝ)+2) * ((n:ℝ)+1)^m * (1/2)^n
def seriesPrice (m : ℕ) : ℝ := ∑' n, seriesTerm m n

theorem seriesPrice_nonneg (m : ℕ) : 0 ≤ seriesPrice m :=
  tsum_nonneg fun _ => by unfold seriesTerm; positivity

theorem series_sum (m : ℕ) (C X : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)+2) * (C * ((n:ℝ)+1)^m * (1/2)^n * X))
      (seriesPrice m * C * X) := by
  have hp (j : ℕ) := Series.summable_majorant j 1 zero_le_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hs : Summable (seriesTerm m) := by
    refine ((hp (m+1)).add (hp m)).congr fun n => ?_
    change 1 * ((n:ℝ)+1)^(m+1) * (1/2)^n + 1 * ((n:ℝ)+1)^m * (1/2)^n = seriesTerm m n
    rw [seriesTerm,pow_succ]
    ring
  refine ((hs.hasSum.mul_right C).mul_right X).congr_fun fun n => ?_
  unfold seriesTerm
  ring

def firstPrice (m : ℕ) (B A : ℝ) := price m * (B * 3^m * 8^2) * A
def tangentPrice (m : ℕ) (B A : ℝ) := seriesPrice m * firstPrice m B A

theorem firstPrice_nonneg {B A : ℝ} (m : ℕ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ firstPrice m B A := by
  have := price_pos m
  unfold firstPrice
  positivity

theorem tangentPrice_nonneg {B A : ℝ} (m : ℕ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ tangentPrice m B A :=
  mul_nonneg (seriesPrice_nonneg _) (firstPrice_nonneg m hB hA)

theorem order_bound (P : Moving) (D : KernelData ε m) {X a A : ℝ}
    (hX : 0 ≤ X) (ha : 0 ≤ a) (haA : a ≤ A) (hs : 8 * growth P * A ≤ 1/2)
    (n : ℕ) :
    (price m / P.L * kernelPrice D (n+2) * growth P ^ n) * (X * a^(n+1)) ≤
      firstPrice m D.cost A / P.L * ((n:ℝ)+1)^m * (1/2)^n * X := by
  have hg := growth_pos P
  have hA := ha.trans haA
  have hD := D.cost_nonneg
  have hp := price_pos m
  have hl := P.Lpos
  have hk : kernelPrice D (n+2) ≤ D.cost * 3^m * 8^2 * ((n:ℝ)+1)^m * 8^n := by
    have hu : ((↑(n+2) : ℝ)+1)^m ≤ (3*((n:ℝ)+1))^m := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hD)
      (show 0 ≤ (8:ℝ)^(n+2) by positivity)).trans_eq ?_
    rw [mul_pow,pow_add]
    ring
  calc
    _ ≤ (price m/P.L * (D.cost * 3^m * 8^2 * ((n:ℝ)+1)^m * 8^n) * growth P ^ n) *
        (X * A^(n+1)) := by gcongr
    _ = firstPrice m D.cost A / P.L * ((n:ℝ)+1)^m * (8 * growth P * A)^n * X := by
      rw [firstPrice,pow_succ A,mul_pow (8 * growth P),mul_pow (8:ℝ)]
      ring
    _ ≤ _ := by
      have := firstPrice_nonneg m hD hA
      gcongr

theorem tangent (P : Moving) (O : Observation (domain ε) m H) (D : KernelData ε m)
    (W : Weights P.Time) (hw : ∀ t, W.w t ≤ 1)
    (back : Space G (ENNReal.ofReal K) W (domain ε) m →L[ℂ] P.Paths G K (domain ε) m)
    (hback : ∀ u j, coeff (back u) j = coeff u j)
    (hμ : 1/P.L^40 < 1/4) (hτ : ∀ x, ‖O.embed x‖ = tau D.q (value 0 x))
    {x : Space G (ENNReal.ofReal K) W (domain ε) m} {g : ℤ → ℝ}
    {A : ℝ} (hx : Charged P W.ω (back x) g) (ha : (∑' j, g j) ≤ A)
    (hs : 8 * growth P * A ≤ 1/2) (hr : 8 * ‖x‖ < 1)
    (z : Space G (ENNReal.ofReal K) W (domain ε) m) :
    P.Y O (back (fderiv ℂ ((graph G W D hw).nonlinear (ENNReal.ofReal K)).sum x z)) ≤
      tangentPrice m D.cost A / P.L * (P.Z O).mass (back z) := by
  let F := graph G W D hw
  let Y := fun u => P.Y O (back u)
  have h₀ : Y 0 = 0 := by unfold Y; rw [map_zero,zero_Y]
  have hadd (u v) : Y (u+v) ≤ Y u + Y v := by
    unfold Y
    rw [map_add]
    exact P.Y_add O _ _
  have hc : Continuous Y := (continuous_Y P O G K).comp back.continuous
  rw [tangentPrice,mul_div_assoc]
  refine FirstGraph.tangent_bound (F.nonlinear (ENNReal.ofReal K)) (a := Y)
    h₀ hadd hc (w := x) (z := z) rfl ((F.nonlinear_bounds _).in_radius hr)
    (series_sum m (firstPrice m D.cost A / P.L) ((P.Z O).mass (back z))) ?_
  intro n i
  exact (insertion P O D W hw back hback hμ hτ hx z i).trans
    (order_bound P D ((P.Z O).mass_nonneg _) (tsum_nonneg hx.2.1) ha hs n)

end GsqgSingular.LateLipschitz
