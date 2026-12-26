/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzBackground
public import GsqgSingular.LateLipschitzRate
public import GsqgSingular.LateAnalyticN
public import GsqgSingular.PreparedOldLateDefs
public import GsqgSingular.LateGraphObserve

@[expose] public section

/-!
# The complete nonlinear difference on the moving lattice

The old exterior term uses the ordinary unweighted ball. The young
term uses its two-point estimate at the initial background. The
series estimate splits off the differential at that same background.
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

open Filter StripTimes PacketBudget
open LateIteration (PlainSmall JetBudget background_safety)

variable {P : Moving} {I : LateGraph.Range} {α d E ε K l C M H δ : ℝ}
  {G : Grid} {m b c : ℕ} {φ : ℝ → ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def constant (I : LateGraph.Range) (m : ℕ) (D C δ : ℝ) :=
  localConstant I m D C + (1 + δ)

theorem constant_pos (I : LateGraph.Range) (m : ℕ) {D : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) : 0 < constant I m D C δ :=
  add_pos (localConstant_pos I m hD hC) (add_pos_of_pos_of_nonneg zero_lt_one hδ)

theorem combine (O : Observation (domain ε) m V) (w : StripProfile α ε φ)
    (hr : P.r₀ ≤ 1) (S : P.Stretch) (D : KernelData ε m)
    (B Bhat : C(P.Time,ℝ)) (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m)
    (f x u v : P.Paths G K (domain ε) m)
    (hs : P.Y O (LateStart.shear ((Moving.vertical (Moving.shear w m (B-Bhat))).act G K)
      (bilinear w hr Bhat) f (x+u) -
      LateStart.shear ((Moving.vertical (Moving.shear w m (B-Bhat))).act G K)
        (bilinear w hr Bhat) f (x+v)) ≤ shearConstant m C / P.L * (P.Z O).mass (u-v))
    (hq : P.Y O (S.Q D (f+x+u) - S.Q D (f+x+v)) ≤
      (tangentPrice m D.cost C / P.L + squareConstant I m D.cost / P.L) * (P.Z O).mass (u-v))
    (h₀ : P.Y O (E₀ (f+x+u) - E₀ (f+x+v)) ≤ 1/P.L * (P.Z O).mass (u-v))
    (h₁ : P.Y O (E₁ (f+x+u) - E₁ (f+x+v)) ≤ δ/P.L * (P.Z O).mass (u-v)) :
    let N := LateAnalytic.nonlinear w hr S D B Bhat E₀ E₁ f
    P.Y O (N (x+u) - N (x+v)) ≤ constant I m D.cost C δ / P.L * (P.Z O).mass (u-v) := by
  intro N
  unfold N LateAnalytic.nonlinear
  rw [LateStart.nonlinear_sub,← add_assoc f x u,← add_assoc f x v]
  refine ((P.Y_add O _ _).trans (add_le_add ((P.Y_add O _ _).trans
    (add_le_add ((P.Y_add O _ _).trans (add_le_add hs hq)) h₀)) h₁)).trans_eq ?_
  unfold constant localConstant
  ring

theorem estimate (I : LateGraph.Range) (hd : 0 < d)
    (w : StripProfile α ε φ) (E : ℝ) (b c m : ℕ) (hC : 0 ≤ C) (M H δ : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ W : Motion (nextScale l) E, W.f ∈ Icc I.lo I.hi → d ≤ W.c₀ →
      let P := W.clock α b c
      let S := W.stretch α b c
      ∀ (O : Observation (domain ε) m V) (D : KernelData ε m),
        (∀ y, ‖O.embed y‖ = tau D.q (value 0 y)) →
      ∀ (hr : P.r₀ ≤ 1) (Bhat : C(Icc W.s 0,ℝ)), ‖W.shearPath - Bhat‖ ≤ epsilon l ^ 2 →
      ∀ (E₀ E₁ : P.Paths (grid H l) (cap M l) (domain ε) m →
            P.Paths (grid H l) (cap M l) (domain ε) m)
        (f x : P.Paths (grid H l) (cap M l) (domain ε) m),
        PreparedOld.Late.Control P ε M H l m E₀ → PreparedYoung.Controlled P α l m δ O E₁ (f+x) →
        Sized P (profile P l) C f → Sized P (profile P l) C x →
        (∃ g, Charged P S.lam (f+x) g ∧ ∑' i, g i ≤ C) →
      let N := LateAnalytic.nonlinear w hr S D W.shearPath Bhat E₀ E₁ f
      ∀ u v : P.Paths (grid H l) (cap M l) (domain ε) m,
        (P.Z O).mass u ≤ P.L ^ (-ballPower α m) →
        (P.Z O).mass v ≤ P.L ^ (-ballPower α m) →
        P.Y O (N (x+u) - N (x+v)) ≤ constant I m D.cost C δ / P.L * (P.Z O).mass (u-v) := by
  have hI := I.pos.le.trans I.upper
  have hs := LateIteration.safety hd hI hC α E b c 0 m
  have he := decay_square (I.bound_L (E := E)) zero_lt_one
  filter_upwards [hs,he,prepared_plain I hd α E b c m hC,early_small I hd α E b c m,
    shear_small I hd α E b c m,linear_small I α E b c m (norm_nonneg (w.heightJet m)),
    tendsto_next.eventually_gt_atTop 4,tendsto_next.eventually_ge_atTop (16*C)]
    with l ht h₀ h₁ h₂ h₃ h₄ hl hc W hW hd' P S O D hτ hr Bhat hB E₀ E₁ f x
      ho hy hf hx hg N u v hu hv
  obtain ⟨g,hg,ha⟩ := hg
  have hsafe : JetBudget S m (P.L^ballPower α m / 128) := (ht W hd' hW.2).1
  have hf' := h₁ W hW hd' f hf
  have hx' := h₁ W hW hd' x hx
  obtain ⟨hA,hu',_,hfu⟩ := background_safety hsafe hf' hx' hu
  obtain ⟨_,hv',_,hfv⟩ := background_safety hsafe hf' hx' hv
  have hu₁ := hu.trans (ball_le_one P α m)
  have hv₁ := hv.trans (ball_le_one P α m)
  obtain ⟨he',hi⟩ := h₂ W hW hd'
  obtain ⟨hI',hJ⟩ := h₃ W hW hd' Bhat hB
  refine combine (I := I) O w hr S D W.shearPath Bhat E₀ E₁ f x u v ?_ ?_ ?_
    (hy.difference hu hv)

  · have hff := hf.mono (profile_le P l m) le_rfl
    have hxx := hx.mono (profile_le P l m) le_rfl
    refine (shear_difference O w hr W.shearPath Bhat hB hff hxx hu₁ hv₁
      (extended_le P l m) (earlyFee_pos P).le (one_div_pos.mpr P.Lpos).le hI' hJ).trans ?_
    exact mul_le_mul_of_nonneg_right (shear_rate (h₄ W hW) C) ((P.Z O).mass_nonneg _)
  · have hsmall : ‖S.toPlain (f+x)‖ + (‖S.toPlain u‖ + ‖S.toPlain v‖) ≤ 1/16 :=
      (add_le_add hA.1 (add_le_add hu'.1 hv'.1)).trans (by norm_num)
    have hq := Q_difference S O D (gap (P := P) hl) hτ hg ha (series_room (P := P) hc rfl)
      (inverse_one I) (stretch_lower W hW α b c) (earlyFee_pos P).le
      (lateFee_nonneg I α m W.positive) hi (scales_late W hW α b c m he') hu hv hsmall
    exact hq.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (square_rate I P α m D.cost_nonneg)) ((P.Z O).mass_nonneg _))
  · have hε : epsilon l ^ 2 ≤ 1 / nextScale l :=
      (le_div_iff₀' W.positive).mpr (h₀ W hW)
    rw [← add_assoc] at hfu hfv
    calc
      _ ≤ 1 / P.L * (P.Z O).mass (f+x+u - (f+x+v)) :=
        ho.lip (u := f+x+u) (v := f+x+v) O hε hfu.2 hfv.2
      _ = _ := by rw [add_sub_add_left_eq_sub]

end GsqgSingular.LateLipschitz
