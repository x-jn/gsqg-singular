/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialVelocity
public import GsqgSingular.OldFieldContinuous
public import GsqgSingular.OldFieldH3

@[expose] public section

/-!
# Projecting the exterior field of the actual finite trial

For a step from i to i+1 the untruncated younger field includes layer i+1.
No support or agreement is assumed in constructing the trial field.
-/

noncomputable section
open Set Real
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain MovingFrame
open TrialUpdate (Trials)
open Causal.Exterior
open PV.Convolution (exteriorVelocity)

variable {α b first c C d R : ℝ} {W : ℕ → Schauder.Window}
  (hα : 1 < α) (hu : α < 2) (B : ℝ) (n i : ℕ)
  {y : Trials W α b first c C → Stage b}

def outer (d : ℝ) (z : Trials W α b first c C) (p : Stage b) (t : ℝ) : Point → Point :=
  OldField.scaled (p.F.δ (w b i) t) (p.F.e t) (p.M t)
    (Causal.Observed.speed hα hu.le B (T_pos b) n z i t +
      exteriorVelocity α (p.F.δ (w b i) t * d) (transpose (p.F.e t))
        (younger hα hu.le B n z i t))

theorem outer_eq (d : ℝ) (z : Trials W α b first c C) (p : Stage b) (t : Icc 0 (T b)) :
    outer hα hu B n i d z p t =
      OldField.trial α (p.F.δ (w b i) t) d (p.F.e t) (p.M t) (Finset.range (i+1))
        (layer hα hu.le B n z t) (younger hα hu.le B n z i t) := by
  unfold outer OldField.trial OldField.old
  rw [speed_sum hα hu.le B n z t i]

abbrev Param (W : ℕ → Schauder.Window) (α b first c C R : ℝ) :=
  (Trials W α b first c C × Causal.Time (T b)) × box R

theorem outer_continuous (hf : 0 < first) (hc : 0 < c) (hd : 0 < d)
    (R : ℝ) (hy : Family y) :
    Continuous fun v : Param W α b first c C R =>
      outer hα hu B n i d v.1.1 (y v.1.1) v.1.2 v.2 := by
  let : TopologicalSpace.PseudoMetrizableSpace Smooth :=
    observe_embedding.toIsInducing.pseudoMetrizableSpace
  let P := Param W α b first c C R
  let z : P → Trials W α b first c C := fun v => v.1.1
  let t : P → Icc (0:ℝ) (T b) := fun v => v.1.2
  let δ : P → ℝ := fun v => (y (z v)).F.δ (w b i) (t v)
  let e : P → Point := fun v => (y (z v)).F.e (t v)
  let X : P → Point := fun v => (δ v • rotation (e v)) v.2
  have hz : Continuous z := continuous_fst.fst
  have ht : Continuous t := continuous_fst.snd
  have hδ : Continuous δ := (hy.frame.δ (w b i)).comp continuous_fst
  have hp : ∀ v, 0 < δ v :=
    fun v => (y (z v)).F.δ_pos (w_pos _ _) (t v).property
  have he : Continuous e := hy.frame.e.comp continuous_fst
  have hX : Continuous X :=
    (hδ.smul (rotation.continuous.comp he)).clm_apply continuous_snd.subtypeVal
  have hv := speed_continuous hα hu.le B n i hz ht hX

  have hyoung : Continuous (fun a : P × Point =>
      younger hα hu.le B n (z a.1) i (t a.1) a.2) :=
    younger_continuous hα hu.le B n i (hz.comp continuous_fst) (ht.comp continuous_fst)
      continuous_snd
  have hfar := OldField.continuous_exterior
    (f := fun v : P => younger hα hu.le B n (z v) i (t v))
    (A := (↑(n-i) : ℝ)) hα hu (hδ.mul continuous_const) (fun v => mul_pos (hp v) hd)
    (transpose.continuous.comp he)
    (fun v => OldField.radius_transpose ((y (z v)).F.unit _ (t v).property))
    hyoung (fun v x => by
      obtain ⟨h₁,h₂⟩ := younger_range hα hu.le hf B n (z v) i (t v) x
      rw [abs_of_nonneg h₁]
      exact h₂.trans (mass_global (zero_lt_one.trans hα) hc n (z v) i)) hX
  have hm := (hy.matrix.comp (hz.prodMk ht)).clm_apply hX
  exact ((hδ.inv₀ (fun v => (hp v).ne')).smul (transpose.continuous.comp he)).clm_apply
    ((hv.add hfar).sub hm)

def fixedOn (α D d R T : ℝ) (F V : Velocity) : Prop :=
  ∀ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, OldField.Realized α D d R (F t)) →
    ∀ t ∈ Icc 0 s, ∀ w, EqOn (within R w (V t)) (within R w (F t)) (box R)

theorem outer_projection :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {b first c C d D R : ℝ}, 0 < first → 0 < c → 0 < D → 0 < d → d ≤ R →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
    ∃ V : Trials W α b first c C → Velocity,
      (∀ z t, t ∈ Icc 0 (T b) → Admissible α D C₀ d R (V z t)) ∧
      (∀ w, ∃ J : C(Trials W α b first c C, C(Causal.Time (T b), C(box R, Point))),
        ∀ z t x, J z t x = within R w (V z t) x) ∧
      ∀ z, fixedOn α D d R (T b) (outer hα hu B n i d z (y z)) (V z) := by
  obtain ⟨C₀, hC, hh⟩ := OldField.recover_projection hα hu
  refine ⟨C₀,hC,?_⟩
  intro b first c C d D R hf hc hD hd hdr W B n i y hy
  obtain ⟨V,hV,hj,_,he⟩ :=
    hh hD hd hdr (fun z => outer hα hu B n i d z (y z))
      (outer_continuous hα hu B n i hf hc hd R hy)
  exact ⟨V,hV,hj,he⟩

end GsqgSingular.TrialYoung
