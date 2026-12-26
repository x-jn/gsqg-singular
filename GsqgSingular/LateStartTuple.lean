/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartExtracted
public import GsqgSingular.Horizontal.LatticeScale

@[expose] public section

/-!
# Kernel cutoff and dilation errors for arbitrary shell tuples
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1250000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet GraphKernel

namespace Window
variable {P : Moving} {G : Grid} {K ε Δ B b R L η d M : ℝ} {m p n : ℕ} {U : Set ℝ}
    (c : Window P U R) (S T : P.Stretch) (D : KernelData ε m)
    (v : Fin (n+2) → P.Paths G K (domain ε) m)

theorem view_term :
    c.view S (S.Qterm D n v) =
      ((graph G (c.W S) D (c.w_le S)).family (n+1)).operator (ENNReal.ofReal K)
        (fun i => c.view S (v i)) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [coeff_view]
  exact S.Qterm_transfer D (c.w_le S) n _ t rfl (fun i k => (c.coeff_view S (v i) k t).symm) j

theorem view_cut (hd : 0 < d) (h₁ : ∀ r, |r| ≤ d → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) :
    c.view S (S.Qterm D n v - S.Qterm D.full n v) =
      ((cut G (c.W S) D (c.w_le S) hd h₁ hχ).family (n+1)).operator (ENNReal.ofReal K)
        (fun i => c.view S (v i)) := by
  rw [map_sub,c.view_term,c.view_term]
  have he := Family.operator_sub
    (H := (cut G (c.W S) D (c.w_le S) hd h₁ hχ).family (n+1))
    (F := (graph G (c.W S) D (c.w_le S)).family (n+1))
    (F' := (graph G (c.W S) D.full (c.w_le S)).family (n+1))
    (fun _ => rfl) (ENNReal.ofReal K)
  rw [he]
  rfl


theorem view_scale (hχ : LogCutoff D.χ M) (hη : 0 ≤ η)
    (hr : ∀ t, (c.W T).ω t / (c.W S).ω t ∈ Icc (1/2:ℝ) 2)
    (hd : ∀ t, |(c.W T).ω t - (c.W S).ω t| ≤ η * (c.W S).ω t) :
    c.view S (S.Qterm D n v - T.Qterm D n v) =
      ((scale G (c.W S) D (c.w_le S) (c.W T) hχ hη hr hd).family (n+1)).operator
        (ENNReal.ofReal K) (fun i => c.view S (v i)) := by
  refine Capped.ext fun j => ?_
  have he := Family.coeff_difference
    (H := (scale G (c.W S) D (c.w_le S) (c.W T) hχ hη hr hd).family (n+1))
    (F := (graph G (c.W S) D (c.w_le S)).family (n+1))
    (F' := (graph G (c.W T) D (c.w_le T)).family (n+1))
    (fun _ => rfl) (u := fun i => c.view S (v i)) (v := fun i => c.view T (v i))
    (fun i k => ContinuousMap.ext fun t => by rw [coeff_view,coeff_view]) j
  rw [he,← c.view_term S,← c.view_term T,map_sub,coeff_sub]
  exact congrArg _ (ContinuousMap.ext fun t => by rw [coeff_view,coeff_view])


theorem tuple_bound {a C : ℝ}
    (F : Expansion G (c.W S) (domain ε) m C a)
    (hL : 1 ≤ L) (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)
    (u : P.Paths G K (domain ε) m)
    (he : c.view S u = (F.family (n+1)).operator (ENNReal.ofReal K)
      (fun i => c.view S (v i))) :
    P.sliceMass U u ≤
      L^m / R * C * (↑(n+2)+1:ℝ)^m * a^(n+2) * ∏ i, L^m * R * P.sliceMass U (v i) := by
  have hp := c.pos
  have hl := zero_lt_one.trans_le hL
  have h := (c.le_view S hL hd u)
  rw [he] at h
  let T' := (F.family (n+1)).operator (ENNReal.ofReal K)
  have ho : ‖T'‖ ≤ C * (↑(n+2)+1:ℝ)^m * a^(n+2) :=
    ((F.family (n+1)).operator_norm _).trans (F.bound _)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg (c.view S (v i))) (fun i _ => c.view_le S hL hu (v i))
  have hmul := (T'.le_opNorm (fun i => c.view S (v i))).trans
    (mul_le_mul ho hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans ho))
  exact h.trans ((mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ L^m/R)).trans_eq
    (by simp only [mul_assoc]))


variable {A : ℝ} (hK : 0 ≤ K) (Z : ℕ → P.Paths G K (domain ε) m)

theorem lifted_bound {a C : ℝ}
    (F : Expansion G (c.W S) (domain ε) m C a)
    (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B) (ha : B * log 2 ≤ A)
    (hL : 1 ≤ L) (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)
    (hs : a * (L^m * R * shellMass U p A Z) ≤ 1/2)
    (u : (Fin (n+2) → ℕ) → P.Paths G K (domain ε) m)
    (he : ∀ k, c.view S (u k) = (F.family (n+1)).operator (ENNReal.ofReal K)
      (fun i => c.view S (Z (k i)))) :
    P.sliceMass U (∑ k ∈ tuples p n, layer (P.admissible hK) Δ (∑ i, k i) (u k)) ≤
      R * orderCost m L C a (shellMass U p A Z) * major m n := by
  have h₀ : 0 ≤ B * log 2 := by positivity
  have hA := h₀.trans ha
  refine (c.toClip.slice_sum _ _).trans ?_
  apply le_trans _ (size_normalized m n (zero_le_one.trans hL) c.pos F.B_nonneg F.A_nonneg
    (shellMass_nonneg Z hA U p) hs)
  unfold shellMass
  rw [← tuple_sum]
  refine Finset.sum_le_sum fun k _ =>
    (c.toClip.slice_layer hK hb hB _ _).trans (mul_le_mul (pow_le_pow_left₀ h₀ ha _) ?_
      (slice_nonneg ..) (pow_nonneg hA _))
  exact c.tuple_bound S (fun i => Z (k i)) F hL hu hd (u k) (he k)


variable (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B) (ha : B * log 2 ≤ A)
    (hL : 1 ≤ L) (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)

include c hb hB ha hL hu hd

theorem term_bound (hs : 8 * (L^m * R * shellMass U p A Z) ≤ 1/2) (n : ℕ) :
    P.sliceMass U (extractedTerm S D hK Z Δ p n) ≤
      R * orderCost m L D.cost 8 (shellMass U p A Z) * major m n :=
  c.lifted_bound S hK Z (graph G (c.W S) D (c.w_le S)) hb hB ha hL hu hd hs
    (fun k => S.Qterm D n (fun i => Z (k i))) (fun _ => c.view_term S D _)

theorem cut_bound (hr : 0 < d) (h₁ : ∀ r, |r| ≤ d → D.χ r = 1)
    (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    (hs : 8 * (L^m * R * shellMass U p A Z) ≤ 1/2) (n : ℕ) :
    P.sliceMass U (extractedTerm S D hK Z Δ p n - extractedTerm S D.full hK Z Δ p n) ≤
      R * orderCost m L (D.cutoffCost d) 8 (shellMass U p A Z) * major m n := by
  unfold extractedTerm
  rw [← Finset.sum_sub_distrib]
  simp only [← layer_sub hK]
  exact c.lifted_bound S hK Z (cut G (c.W S) D (c.w_le S) hr h₁ hχ) hb hB ha hL hu hd hs
    (fun k => S.Qterm D n (fun i => Z (k i)) - S.Qterm D.full n (fun i => Z (k i)))
    (fun _ => c.view_cut S D _ hr h₁ hχ)


theorem scale_bound (hχ : LogCutoff D.χ M) (hη : 0 ≤ η)
    (hr : ∀ t : P.Time, (t:ℝ) ∈ U → T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2)
    (hdiff : ∀ t : P.Time, (t:ℝ) ∈ U → |T.lam t - S.lam t| ≤ η * S.lam t)
    (hs : 32 * (L^m * R * shellMass U p A Z) ≤ 1/2) (n : ℕ) :
    P.sliceMass U (extractedTerm S D hK Z Δ p n - extractedTerm T D hK Z Δ p n) ≤
      R * orderCost m L (D.cost * (2*(5+M)*η)) 32 (shellMass U p A Z) * major m n := by
  unfold extractedTerm
  rw [← Finset.sum_sub_distrib]
  simp only [← layer_sub hK]
  have h₁ (t) : (c.W T).ω t / (c.W S).ω t ∈ Icc (1/2:ℝ) 2 := hr _ (c.inside t)
  have h₂ (t) : |(c.W T).ω t - (c.W S).ω t| ≤ η * (c.W S).ω t :=
    hdiff _ (c.inside t)
  exact c.lifted_bound S hK Z (scale G (c.W S) D (c.w_le S) (c.W T) hχ hη h₁ h₂)
    hb hB ha hL hu hd hs
    (fun k => S.Qterm D n (fun i => Z (k i)) - T.Qterm D n (fun i => Z (k i)))
    (fun _ => c.view_scale S T D _ hχ hη h₁ h₂)

end Window
end GsqgSingular.LateStart
