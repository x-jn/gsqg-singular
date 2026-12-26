/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartConstants

@[expose] public section

/-!
# Moving and terminal kernels on the same shell tuple
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator (StripProfile signedProfile)
open Moving.Stretch (data finiteKernel changeCost)
open PreparedYoung.Packet

variable {α ε Q E L K R J e δ θ d Δ B B' b₀ b₁ W : ℝ} {φ χ : ℝ → ℝ}
    {m p : ℕ} {G : Grid} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hχ : GraphKernel.Window χ)
    (I : LateGraph.Range) (A : Motion L E) (b c : ℕ)
    (hf : A.f ∈ Icc I.lo I.hi)
    (O : Observation (domain ε) m X) (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K (A.clock α b c).base B b₀)
    (hB : 0 ≤ B) (ha : B * log 2 ≤ W)
    (h : Margins (A.clock α b c) R J e δ θ)
    (hc : ClockCosts (A.clock α b c) (A.stretch α b c) (data w hm hp) R
      (A.full w hm hp b c).cost ‖A.shearPath‖)
    (hc' : ConstantCosts w hm hp I J)
    (hterm : Motion.distance L ≤ I.lo) (hθ : Motion.distance L ≤ δ)
    (hd : 0 < d) (ht : d^(-(α-1)) ≤ e)
    (Z Pr : ℕ → (A.clock α b c).Paths G K (domain ε) m)
    (hs : ShellSizes (A.clock α b c) p W R J Z Pr)

include hb hB ha h hc hc' hterm hθ hd ht hs

theorem extracted_motion :
    let P := A.clock α b c
    let S := A.stretch α b c
    let T := frozen P I hf
    let D := finiteKernel (data w hm hp) hχ d
    Summable (extractedTerm S D hK Z Δ p) ∧ Summable (extractedTerm T D.full hK Z Δ p) ∧
      P.Y O (extracted S D hK Z Δ p - mult (S.ratio T) (extracted T D.full hK Z Δ p)) ≤ θ+θ := by
  intro P S T D
  have hD : D.cost ≤ J := hc'.kernel
  have hi := always_inScale S P.I
  have hj : inScale S P.J I.ceiling := motion_late_scale (α := α) I A b c hf
  have hi' : inScale T P.I S.maxScale := motion_frozen_scale (α := α) I A b c hf
  have hj' : inScale T P.J I.ceiling := always_inScale T P.J
  have hW : 0 ≤ W := (by positivity : 0 ≤ B * log 2).trans ha
  obtain ⟨h₁,h₂⟩ := shell_converges Z Pr h hs S hW hc.scale hj hc'.scale
  have h₂' : 8 * (I.ceiling^m * P.r₀ * shellMass P.J p W Z) ≤ 1/2 := by linarith only [h₂]
  have hV := extracted_summable S D hK Z hb hB ha hi hj h₁ h₂'
  have hU := extracted_summable S D.full hK Z hb hB ha hi hj h₁ h₂'
  have hT := extracted_summable T D.full hK Z hb hB ha hi' hj' h₁ h₂'
  refine ⟨hV,hT,(price P O _).trans (add_le_add ?_ ?_)⟩
  · have hr := motion_ratio (α := α) I A b c hf hterm
    have hlo := zero_le_one.trans I.one_le_ceiling
    have hη := mul_nonneg (inv_nonneg.mpr I.pos.le) (Motion.distance_pos L).le
    have hη' := mul_le_mul hc'.lower hθ (Motion.distance_pos L).le h.late.pos.le
    have hl := kernel_late S T D hK Z hb hB ha (S.ratio T) (fun t hu => (hr t hu).2.2)
      hη hj hj' h₂ (half_pos hd) (hχ.scaled_one hd) (fun _ => hχ.range _)
      (fun t hu => (hr t hu).1) (fun t hu => (hr t hu).2.1) hV hU hT
    have htail : D.cutoffCost (d/2) ≤ J * δ := by
      rw [cutoff_power D hd]
      exact mul_le_mul hc'.cutoff (ht.trans h.tiny') (Real.rpow_pos_of_pos hd _).le
        h.late.pos.le
    exact kernel_late_small D Z h.late hη hη' hlo hc'.scale hD hc'.major hc'.outer
      (half_pos hd) htail hW hs.last hl
  · have hβ := ratio_bound S T (fun _ => rfl) A.lower
    have hi₀ := kernel_early S T D hK Z hb hB ha (S.ratio T) (fun t _ => hβ t)
      zero_le_one hi hi' h₁ hV hT
    exact kernel_early_small S D Z h.early h.earlyRadius hc.early hc.scale (hD.trans h.nested)
      (hc'.major.trans h.nested) hW hs.first hi₀


theorem shell_motion :
    let P := A.clock α b c
    let S := A.stretch α b c
    let T := frozen P I hf
    let F := A.cut w hm hp b c hχ d
    let V := T.full w hm hp 0
    P.Y O (series (P.admissible hK) Δ p
      (fun j => F.act G K (Z j) - mult (S.ratio T) (V.act G K (Z j)))) ≤ θ+θ := by
  intro P S T F V
  let D := data w hm hp
  let H := A.full w hm hp b c
  have hf' : F.cost ≤ R := (S.same_cost w hm hp A.shearPath hχ d).trans_le hc.full
  have hv : V.cost ≤ R := (frozen_cost w hm hp I (P := P) hf).trans
    (hc'.frozen.trans h.nested)
  have hβ := ratio_bound S T (fun _ => rfl) A.lower
  have ht₀ := S.oneCost_nonneg (D.cutoffCost_nonneg (half_pos hd)) m
  have hm₀ := Motion.distance_pos L
  have hv₀ := Moving.Stretch.changeCost_nonneg w hm hp (zero_le_one.trans I.one_le_ceiling)
  have hr := Motion.late_slice (G := G) (K := K) w hm hp I A b c T hf hterm (fun _ => rfl)
  have hl := linear_late F H V (S.ratio T) ht₀
    (S.operator_close D (Moving.shear w m A.shearPath) hχ hd) (G := G) (K := K) hr
  refine shifted_small O hK F V (S.ratio T) Z h.early h.late hc.early h.earlyRadius
    hc'.outer hf' hv hb hB ha hβ hs.early hs.late (add_nonneg ht₀ (mul_nonneg hv₀ hm₀.le))
    ?_ hl
  have hu : S.oneCost m (D.cutoffCost (d/2)) ≤ δ := by
    rw [S.tailCost_power D hd]
    exact (mul_le_mul hc.tail ht (Real.rpow_pos_of_pos hd _).le h.early.pos.le).trans h.tiny
  rw [mul_assoc (2:ℝ),two_mul]
  exact add_le_add (hu.trans (le_mul_of_one_le_left h.late.2.1 h.late.1))
    (mul_le_mul hc'.variation hθ hm₀.le h.late.pos.le)

end GsqgSingular.LateStart
