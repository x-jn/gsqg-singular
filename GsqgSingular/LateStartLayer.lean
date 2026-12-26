/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartExtracted

@[expose] public section

/-!
# Operations commuting with every cutoff power
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K ε Δ B b A : ℝ} {m p : ℕ}
    {E : Set ℝ} [CompactSpace E] (hK : 0 ≤ K)

theorem layer_add (Δ : ℝ) (j : ℕ) (u v : P.Paths G K E m) :
    layer (P.admissible hK) Δ j (u+v) =
      layer (P.admissible hK) Δ j u + layer (P.admissible hK) Δ j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layer_succ,ih,layer_succ,layer_succ]
    exact map_add _ _ _

theorem series_add (Δ : ℝ) (p : ℕ) (Z V : ℕ → P.Paths G K E m) :
    series (P.admissible hK) Δ p (fun j => Z j + V j) =
      series (P.admissible hK) Δ p Z + series (P.admissible hK) Δ p V := by
  simp only [series,layer_add hK,Finset.sum_add_distrib]

theorem series_sub (Δ : ℝ) (p : ℕ) (Z V : ℕ → P.Paths G K E m) :
    series (P.admissible hK) Δ p (fun j => Z j - V j) =
      series (P.admissible hK) Δ p Z - series (P.admissible hK) Δ p V := by
  simp only [series,layer_sub hK,Finset.sum_sub_distrib]

theorem mask_intertwine (hb : CutBound G Δ 0 m K P.base B b)
    (R : P.Paths G K E m →L[ℂ] P.Paths G K E m)
    (hR : ∀ n u, R ((P.admissible hK).shift G E m n u) =
      (P.admissible hK).shift G E m n (R u)) (u : P.Paths G K E m) :
    R (win (P.admissible hK) Δ u) = win (P.admissible hK) Δ (R u) := by
  have hv := R.hasSum ((P.admissible hK).mask_apply hb.summable u)
  exact hv.unique (((P.admissible hK).mask_apply hb.summable (R u)).congr_fun
    fun n => by rw [map_smul,hR])


theorem series_intertwine (hb : CutBound G Δ 0 m K P.base B b)
    (R : P.Paths G K E m →L[ℂ] P.Paths G K E m)
    (hR : ∀ n u, R ((P.admissible hK).shift G E m n u) =
      (P.admissible hK).shift G E m n (R u)) (p : ℕ) (Z : ℕ → P.Paths G K E m) :
    R (series (P.admissible hK) Δ p Z) = series (P.admissible hK) Δ p (fun j => R (Z j)) := by
  unfold series
  rw [map_sum]
  have hf (z : P.Paths G K E m) (j : ℕ) :
      R (layer (P.admissible hK) Δ j z) = layer (P.admissible hK) Δ j (R z) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [layer_succ,layer_succ,mask_intertwine hK hb R hR,ih]
  exact Finset.sum_congr rfl fun _ _ => hf _ _

abbrev mult (β : C(P.Time,ℂ)) : P.Paths G K E m →L[ℂ] P.Paths G K E m :=
  (clock G (ENNReal.ofReal K) P.W E m β).map

theorem mult_series (hb : CutBound G Δ 0 m K P.base B b)
    (β : C(P.Time,ℂ)) (p : ℕ) (Z : ℕ → P.Paths G K E m) :
    mult β (series (P.admissible hK) Δ p Z) =
      series (P.admissible hK) Δ p (fun j => mult β (Z j)) := by
  refine series_intertwine hK hb (mult β) ?_ p Z
  intro n u
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  unfold mult
  rw [Admissible.shift_coeff,clock_coeff,clock_coeff,Admissible.shift_coeff]

theorem series_image (hb : CutBound G Δ 0 m K P.base B b)
    (R : P.Paths G K (domain ε) m →L[ℂ] P.Paths G K (domain ε) m)
    (Z : ℕ → P.Paths G K (domain ε) m) (p : ℕ) (t : P.Time) (x : ℝ) (y : domain ε) :
    observe G (ENNReal.ofReal K) P.W m t x y
      (series (P.admissible hK) Δ p (fun j => R (Z j))) =
      observe G (ENNReal.ofReal K) P.W m t x y
        (R (pureTail p (eta G Δ 0 x:ℂ) Z)) := by
  simp only [series,pureTail,map_sum,map_smul,smul_eq_mul,observe_layer hK hb]


theorem series_bound {U : Set ℝ} (c : Clip P U) (hb : CutBound G Δ 0 m K P.base B b)
    (hB : 0 ≤ B) (ha : B * log 2 ≤ A) (p : ℕ) (Z : ℕ → P.Paths G K E m) :
    P.sliceMass U (series (P.admissible hK) Δ p Z) ≤
      ∑ j ∈ Finset.Icc 2 p, A^j * P.sliceMass U (Z j) := by
  refine (c.slice_sum (Finset.Icc 2 p) (fun j => layer (P.admissible hK) Δ j (Z j))).trans ?_
  refine Finset.sum_le_sum fun j _ => (c.slice_layer hK hb hB _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (slice_nonneg ..)

end GsqgSingular.LateStart
