/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPair
public import GsqgSingular.OldFieldContinuous
public import GsqgSingular.Interaction

@[expose] public section

/-!
# Recovering the full exterior jet along actual trajectories

We derive continuity from smoothness in physical variables and positivity
of the scale. No mixed time derivative of the rotating frame is assumed.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame FirstProfile TorusFlow Synthesis Causal.Exterior
open Causal (Time)

variable {P : Type} [TopologicalSpace P] [FirstCountableTopology P]
    {α T d D R δ : ℝ} {G F : Path} {e z : P → Point} {w : P → ℝ} {t : P → Time T}

theorem continuous_pair (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hg : UniformDecay.Regular T G) (hf : UniformDecay.Regular T F)
    (ht : Continuous t) (he : Continuous e) (h₁ : ∀ p, dot (e p) (e p) = 1)
    (hw : Continuous w) (h₀ : ∀ p, 0 < w p) (hz : Continuous z) :
    Continuous (fun p => trial α (w p) d (e p) (jac α (G (t p))) {0}
      (fun _ => G (t p)) (F (t p)) (z p)) := by
  let X : P → Point := fun p => (w p • rotation (e p)) (z p)
  have hX : Continuous X := (hw.smul (rotation.continuous.comp he)).clm_apply hz
  have hV : TorusFlow.Regular T (fun r => velocity α (G r)) :=
    of_smooth hg.positive (Interaction.velocity_smooth hu.le hg)
      (fun _ _ => velocity_periodic _ _)
  have hc : Continuous (fun p => velocity α (G (t p)) (X p)) :=
    hV.continuous.comp_continuous (ht.subtypeVal.prodMk hX) (fun p => ⟨(t p).property,trivial⟩)
  have hm : Continuous (fun p => jac α (G (t p))) :=
    hV.derivative.comp_continuous (ht.subtypeVal.prodMk continuous_const)
      (fun p => ⟨(t p).property,trivial⟩)
  obtain ⟨A,hA⟩ := compact_bound hf.smooth.continuousOn hf.periodic
  have hf' : Continuous (fun q : P × Point => F (t q.1) q.2) :=
    hf.smooth.continuousOn.comp_continuous
      ((ht.subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨(t q.1).property,trivial⟩)
  have hfar := continuous_exterior (f := fun p => F (t p)) (A := A) ha hu
    (hw.mul continuous_const) (fun p => mul_pos (h₀ p) hd) (transpose.continuous.comp he)
    (fun p => radius_transpose (h₁ p)) hf' (fun p x => hA _ (t p).property x) hX
  simp only [trial,old,Finset.sum_singleton,scaled,Pi.add_apply]
  exact ((hw.inv₀ (fun p => (h₀ p).ne')).smul (transpose.continuous.comp he)).clm_apply
    ((hc.add hfar).sub (hm.clm_apply hX))

theorem projected_pair (ha : 1 < α) (hu : α < 2) (hD : 0 < D) (hd : 0 < d)
    (hdR : d ≤ R) (hg : UniformDecay.Regular T G) (hf : UniformDecay.Regular T F)
    {e : P → ℝ → Point} {w : P → ℝ → ℝ}
    (he : Continuous (fun p : P × Time T => e p.1 p.2))
    (h₁ : ∀ p t, t ∈ Icc 0 T → dot (e p t) (e p t) = 1)
    (hw : Continuous (fun p : P × Time T => w p.1 p.2))
    (h₀ : ∀ p t, t ∈ Icc 0 T → 0 < w p t) :
    let V := fun p t => trial α (w p t) d (e p t) (jac α (G t)) {0} (fun _ => G t) (F t)
    ∃ (C : ℝ) (W : P → Velocity), 0 < C ∧
      (∀ p t, t ∈ Icc 0 T → Admissible α D C d R (W p t)) ∧
      (∀ v, ∃ J : C(P,C(Time T,C(box R,Point))), ∀ p t z, J p t z = within R v (W p t) z) ∧
      (∀ p q t, t ∈ Icc 0 T → sqError R (W p t) (W q t) ≤ sqError R (V p t) (V q t)) ∧
      (∀ p b, b ∈ Icc 0 T → (∀ t ∈ Icc 0 b, Realized α D d R (V p t)) →
        ∀ t ∈ Icc 0 b, ∀ v, EqOn (within R v (W p t)) (within R v (V p t)) (box R)) := by
  intro V
  obtain ⟨C,hC,h⟩ := recover_projection ha hu
  refine ⟨C,?_⟩
  have hc : Continuous (fun z : (P × Time T) × box R => V z.1.1 z.1.2 z.2) :=
    continuous_pair ha hu hd hg hf continuous_fst.snd (he.comp continuous_fst)
      (fun z => h₁ _ _ z.1.2.property) (hw.comp continuous_fst)
      (fun z => h₀ _ _ z.1.2.property) continuous_snd.subtypeVal
  obtain ⟨W,hW⟩ := h hD hd hdR V hc
  exact ⟨W,hC,hW⟩

/-- A unit vector is the full orientation parameter in two dimensions. -/
abbrev Orientation := {o : Point // dot o o = 1}

theorem all_frames (ha : 1 < α) (hu : α < 2) (hD : 0 < D) (hd : 0 < d)
    (hdR : d ≤ R) (hδ : 0 < δ) {g f : Field} {θ : Path} {u : Velocity}
    (h : Solves α (center (g+f)) T θ u) (hg : SmoothPeriodic g) (hf : SmoothPeriodic f) :
    let G := passive (of_solves h) g
    let F := passive (of_solves h) f
    let V := fun (o : Point) t => trial α δ d o (jac α (G t)) {0} (fun _ => G t) (F t)
    (∀ t ∈ Icc 0 T, ∀ o, dot o o = 1 → Realized α D d R (V o t)) →
    ∀ v, ∃ J : C(Orientation,C(Time T,C(box R,Point))),
      ∀ o t z, J o t z = within R v (V o t) z := by
  intro G F V hr v
  obtain ⟨_,W,_,_,hj,_,hfix⟩ :=
    projected_pair (e := fun o : Orientation => fun _ => (o:Point)) (w := fun _ _ => δ)
      ha hu hD hd hdR (passive_regular (of_solves h) h.velocitySmooth hg)
      (passive_regular (of_solves h) h.velocitySmooth hf)
      continuous_fst.subtypeVal (fun o _ _ => o.property) continuous_const (fun _ _ _ => hδ)
  obtain ⟨J,hJ⟩ := hj v
  refine ⟨J,?_⟩
  intro o t z
  exact (hJ o t z).trans (hfix o T (right_mem_Icc.mpr h.positive.le)
    (fun _ ht => hr _ ht _ o.property) _ t.property v z.property)

end GsqgSingular.OldField
end
