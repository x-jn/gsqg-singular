/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotion
public import GsqgSingular.PacketBudgetTrackedWitness
public import GsqgSingular.LateGraphParametric

@[expose] public section

/-!
# Continuous cutoff errors on the clocks of the projected problem

No continuity of initial times is assumed in the definition of
Parametric. The shear lower bound supplies it. Constancy of the
terminal frequency allows the same lattice carrier to be used.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open StripTimes Set
open FirstScale (growth)
open LateGraph (Motion)
open PV.Convolution (taper)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

universe u
variable {F : Type u} [TopologicalSpace F]
    {L l α ε H C E c ω a : ℝ} {m p : ℕ} {φ χ : ℝ → ℝ} {Z : Carrier.Coeff}

theorem motion_start_continuous {D : F → Motion L E} (h : Motion.Parametric D a) :
    Continuous fun x => (D x).s :=
  continuous_start (fun x => (D x).schedule)
    (inv_pos.mpr (pow_pos (Hyperplane.scaleQ_pos L) 3))
    (fun x => ⟨h.start x,(D x).negative.le⟩) h.shear

def MotionWork (D : F → Motion (nextScale l) E) (a α ε H C : ℝ)
    (m p : ℕ) (φ χ : ℝ → ℝ) (Z : Carrier.Coeff) : Prop :=
  ∀ b j : ℕ,
    let P := fun x => (D x).clock α b j
    let lam := fun x => (D x).lam
    let G := LateGraph.grid H l
    let η := LateGraph.eta G (radius α 30 l) 0
    TrackedWork P a G (cap C l) ε m lam
      (fun s r x y => (packetError χ (radius α 20 l) α φ s Z p r η x y:ℂ)) (epsilon l^3) ∧
    TrackedWork P a G (cap C l) ε m lam
      (fun s r => trailingError χ (radius α 20 l) α φ s Z p r η) (epsilon l^3)

theorem TrackedAt.motion {D : F → Motion (nextScale l) E}
    (ht : TrackedAt.{u} l α ε H C E c ω m p φ χ Z) (h : Motion.Parametric D a)
    (hf : ∀ x, (D x).f = ω) (hc : ∀ x, c ≤ (D x).c₀) :
    MotionWork D a α ε H C m p φ χ Z := by
  intro b j
  refine ht a (fun x => (D x).clock α b j) (fun x => (D x).lam) (fun x => (D x).B)
    (fun x => (D x).law) hf (fun x => motion_start (D x) α b j) ?_ ?_ h.start h.scale h.shear
  · intro x
    exact congrArg (fun v => growth v (nextScale l)) (hf x)
  · intro x
    rw [(D x).growth_duration]
    exact mul_le_mul_of_nonneg_right (hc x) (D x).positive.le

def submotion (A : Motion (nextScale l) E) (α : ℝ) (x : cuts (A.clock α 0 0)) :
    Motion (nextScale l) E :=
  { A with
      s := x
      law := clipped_clock (P := A.clock α 0 0) (l:=l) A.law x }

theorem submotion_parametric (A : Motion (nextScale l) E) (α : ℝ) :
    Motion.Parametric (submotion A α) A.s := by
  let P := A.clock α 0 0
  exact ⟨fun x => x.property.1,
    clipped_extension (P:=P) A.schedule.cont_lam,
    clipped_extension (P:=P) A.schedule.cont_shear⟩

theorem TrackedAt.motion_cuts (ht : TrackedAt.{0} l α ε H C E c ω m p φ χ Z)
    (A : Motion (nextScale l) E) (hf : A.f = ω) (hc : c ≤ A.c₀) :
    (∃ x y, (submotion A α x).s = A.s ∧ (submotion A α x).s < (submotion A α y).s) ∧
    MotionWork (submotion A α) A.s α ε H C m p φ χ Z := by
  refine ⟨?_,ht.motion (submotion_parametric A α) (fun _ => hf) (fun _ => hc)⟩
  obtain ⟨z,hz,hv⟩ := exists_between A.law.start
  exact ⟨⟨A.s,le_rfl,A.law.start⟩,⟨z,hz.le,hv⟩,rfl,hz⟩

end GsqgSingular.PacketBudget
