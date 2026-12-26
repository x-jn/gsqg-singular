/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticFamily
public import GsqgSingular.LateAnalyticPad
public import GsqgSingular.LateAnalyticTransfer

@[expose] public section

/-!
# Representing a moving homogeneous term on one fixed interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration

variable (I : Set ℝ) [CompactSpace I] {G : Grid} {K ε : ℝ}
    {m : ℕ} {P : Moving} (S : Stretch P) (D : KernelData ε m)

def clamped : Weights I :=
  { LateIteration.uniform I with
    ω := S.lam.comp (clamp I P)
    ω_pos := fun _ => S.pos _ }

def commonCost (L : ℝ) (n : ℕ) :=
  L^m * (D.cost * (n + 1 : ℝ)^m * 8^n) * (L^m)^n

theorem commonCost_nonneg {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ commonCost D L n := by
  have hc := D.cost_nonneg
  unfold commonCost
  positivity

theorem commonCost_mono {L R : ℝ} (hL : 0 ≤ L) (h : L ≤ R) (n : ℕ) :
    commonCost D L n ≤ commonCost D R n := by
  have hc := D.cost_nonneg
  have hR := hL.trans h
  unfold commonCost
  gcongr

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [CompactSpace I] in
theorem common_bound (k : ι → ℝ) (v : ι → C(I,Jet (domain ε) m)) (t : I) :
    A 1 (∑ i, k i) (D.kernel (S.clamped I) k v t) ≤
      commonCost D S.maxScale (Fintype.card ι) * ∏ i, A 1 (k i) (v i t) := by
  have hp := S.nonneg
  have hc := D.cost_nonneg
  let s := clamp I P t
  have h : (S.clamped I).ω t = S.lam s := rfl
  refine (S.to_one s _ _).trans ((mul_le_mul_of_nonneg_left
    (D.kernel_bound (S.clamped I) k v t) (pow_nonneg hp m)).trans ?_)
  rw [h]
  have ht := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => A_nonneg (S.pos s).le (k i) (v i t))
    (fun i _ => S.of_one s (k i) (v i t))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at ht
  unfold commonCost
  rw [← mul_assoc, mul_assoc (_ * _) _ (∏ i, A 1 (k i) (v i t))]
  exact mul_le_mul_of_nonneg_left ht (by positivity)


def commonFamily (G : Grid) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Family G (fun _ : ι => LateIteration.uniform I) (LateIteration.uniform I) (domain ε) m :=
  Capped.lift G _ (fun k => D.kernel (S.clamped I) (fun i => G.freq (k i))) _
    (commonCost_nonneg D S.nonneg (Fintype.card ι)) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)
    (fun t => by
      change (∏ _ : ι, (1:ℝ)) ≤ 1
      simp)
    (fun _ => S.common_bound I D _)

omit [CompactSpace I] in
theorem commonFamily_cost {L : ℝ} (h : S.maxScale ≤ L) :
    (S.commonFamily I D G ι).cost ≤ commonCost D L (Fintype.card ι) :=
  commonCost_mono D S.nonneg h _

theorem common_Qterm (n : ℕ) (u : Fin (n+2) → P.Paths G K (domain ε) m) :
    pad I (S.Qterm D n u) =
      (S.commonFamily I D G (Fin (n+2))).operator 0 (fun i => pad I (u i)) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [pad_coeff,ContinuousMap.comp_apply,Qterm,coeff_ofPlain]
  refine transfer (clamp I P t) t (fun k => ?_) j
  refine kernel_transfer D (W := S.plain) (W' := S.clamped I)
    (u := paths (fun i => S.toPlain (u i)) k) (v := paths (fun i => pad I (u i)) k)
    (fun i => G.freq (k i)) _ _ rfl ?_
  intro i
  rw [paths,paths,coeff_toPlain,pad_coeff]
  rfl

end GsqgSingular.LateGraph.Moving.Stretch
