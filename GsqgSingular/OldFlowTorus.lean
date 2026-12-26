/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowActual
public import GsqgSingular.OldFlowCharges

@[expose] public section

/-!
# Torus confinement through both sides of any jump

A marked point is specified by cutting a charged history into a past
and a future. This includes both possible endpoints of a jump as well
as every interior point on a continuously moving piece.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame Scales FrameChain LayerScale
open GsqgSingular.Quotient (Torus project)
open TrialUpdate (Trials)
open BareTangent (previousStage previousWidth)
open Causal.Observed (speed speed_regular)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {U : Velocity} {k : ℝ → ℝ} {a S t v l T₀ m : ℝ}
    {x r y : Torus} {M : ℝ → Mat} {G : Frame T₀ M}

theorem TorusReach.nonneg (h : TorusReach U k a x t y m) : 0 ≤ m := by
  induction h with
  | arc h => exact h.mass
  | jump hm => exact hm
  | trans _ _ h₁ h₂ => exact add_nonneg h₁ h₂

def Via (U : Velocity) (k : ℝ → ℝ) (x : Torus) (t : ℝ) (y : Torus) (m s : ℝ) (r : Torus) : Prop :=
  ∃ c d, TorusReach U k 0 x s r c ∧ TorusReach U k s r t y d ∧ c+d = m

theorem TorusReach.refl (U : Velocity) (k : ℝ → ℝ) (a : ℝ) (x : Torus) :
    TorusReach U k a x a x 0 := by
  simpa only [Quotient.project_rep] using (Reach.refl U k a (Quotient.rep x)).torus

theorem TorusReach.split {b r : ℝ} (h : TorusReach U k a x b y m) (hr : r ∈ Icc a b) :
    ∃ z c d, TorusReach U k a x r z c ∧ TorusReach U k r z b y d ∧ c+d = m := by
  induction h with
  | @arc a b X F d h =>
    have hl := h.restrict le_rfl hr.1 hr.2
    have hh := h.restrict hr.1 hr.2 le_rfl
    exact ⟨project (X r),_,_,.arc hl,.arc hh,intervalIntegral.integral_add_adjacent_intervals
      hl.density hh.density⟩
  | @jump t x y m hm he =>
    have heq : r = t := le_antisymm hr.2 hr.1
    subst r
    exact ⟨x,0,m,TorusReach.refl _ _ _ _,.jump hm he,zero_add m⟩
  | @trans a b c x y z m n h₁ h₂ ih₁ ih₂ =>
    rcases le_total r b with hl|hh
    · obtain ⟨w,k,l,hk,hl,hkl⟩ := ih₁ ⟨hr.1,hl⟩
      exact ⟨w,k,l+n,hk,.trans hl h₂,by rw [← add_assoc,hkl]⟩
    · obtain ⟨w,k,l,hk,hl,hkl⟩ := ih₂ ⟨hh,hr.2⟩
      exact ⟨w,m+k,l,.trans h₁ hk,hl,by rw [add_assoc,hkl]⟩

theorem TorusReach.via {s : ℝ} (h : TorusReach U k 0 x t y m) (hs : s ∈ Icc 0 t) :
    ∃ r, Via U k x t y m s r := h.split hs

theorem TorusReach.final (h : TorusReach U k 0 x t y m) :
    Via U k x t y m t y := ⟨m,0,h,.refl _ _ _ _,add_zero _⟩

def TorusSupports (G : Frame T₀ M) (v l a S : ℝ) (U : Velocity) (k : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ ⦃x t y m s r⦄, Via U k x t y m s r → t ≤ S → torusLength x / k 0 + m ≤ B →
    ∃ q, project q = r ∧ Inside G v l a s q

theorem Supports.on_torus {B : ℝ} (h : Supports G v l a S U k B)
    (hu : ∀ t ∈ Icc 0 S, Periodic (U t)) : TorusSupports G v l a S U k B := by
  rintro x t y m s r ⟨c,d,hfirst,hnext,rfl⟩ ht hB
  exact h.torus hu hfirst (hnext.time.trans ht) (by linarith only [hB,hnext.nonneg])

theorem both_torus {α : ℝ} (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' S : ℝ} {n i : ℕ}
      {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b},
      FiniteHistory.physical ha hu n B z S → S ≤ T b → 0 < first → LayerScale.Growth b c' C' n (lengths y) →
      TrialWidths.TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      i ≤ n → Covered ha hu B S n z y i →
      let F := (previousStage y i).F
      let v := previousWidth b first i
      let k := (y i).F.δ (w b i)
      let l := L b i
      ∃ a, TorusSupports F v l a S (speed ha hu.le B (T_pos b) n z i) k (allowance l) ∧
        TorusSupports F v l a S (rowVelocity ha hu B n z y i) k (allowance l/2) := by
  filter_upwards [both_budgets ha hu] with b hbud
  intro first B c C c' C' S n i W z y hp hs hf hg hm he hi h F v k l
  obtain ⟨a,hV,hU⟩ := hbud hs hf hg hm he hi h
  have hr := BareTangent.wind_regular ha hu B n z y hi hp.2.positive hs
  exact ⟨a,hV.on_torus (speed_regular hp hs i).periodic,hU.on_torus hr.periodic⟩

end GsqgSingular.OldFlow
end
