/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileCriteria
public import GsqgSingular.MovingProfileJoined
public import GsqgSingular.MovingProfilePrepared
public import GsqgSingular.SlowGraphStream
public import GsqgSingular.TrialChoiceAssembled

@[expose] public section

/-!
# Trial rows reconstructed from a late graph and its joining data

No early profile is part of the inputs. Its joint continuity and
physical test follow from the selected exterior data. Pointwise
high-order estimates are for that very same solution.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters FrameData Selected project youngPath)
open TrialUpdate (Domain packetRate packetRate_bounds)
open TrialChoice (rule)
open UniformDecay (time)
open BareGlue (Track)
open OldField (strip)
open StripTimes (epsilon)
open OldFlow (Crossing)

variable {b first c C₀ B : ℝ} {cap : ℕ → ℝ} {n i l m : ℕ}
  {β τ e κ K A Dg C' : ℝ} {φ : ℝ → ℝ} {D V r : ℕ → ℝ}

def TraceOrders (a : Parameters) (D V r : ℕ → ℝ) (l S : ℝ)
    (s : EarlyEnergy.Stream) (g : Field) : Prop :=
  EarlyEnergy.Stream.Joining (a.tune 8) l S s.Wb g ∧
  ∀ k, r k ≤ l →
    let p := (a.adjust (D k) (V k)).tune k
    s.Slow p l S ∧ EarlyEnergy.Stream.Joining p l S s.Wb g

def Profiles (a : Parameters) (c C' C₀ τ β e κ K A Dg : ℝ) (φ : ℝ → ℝ)
    (l m : ℕ) (D V r : ℕ → ℝ) : Prop :=
  ∀ᶠ b : ℝ in atTop, ∀ {first B : ℝ} {cap : ℕ → ℝ} {n i : ℕ}
    {Y : Domain a.α b first c a.H cap → Stage b}
    {P : C(Domain a.α b first c a.H cap × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))},
    0 < first → first ≤ 1 → L b 0 ^ (-TrialChoice.price a.α) ≤ first ^ a.α →
    0 < B → i < n → FrameChain.Family Y → (∀ x, (Y x).admissible c a.H τ i) →
    Selected a C' τ B n i m Y P →
    let X := Domain a.α b first c a.H cap
    ∃ (Z : EarlyEnergy.Family (a.tune 8) a.H a.lo a.hi (L b i) (T b) (H b i) X)
      (Wb U : X → Path),
      Z.Normalized Wb ∧ Joint 1 (fun x t => U x (Z.S x+(T b-Z.S x)*t)) ∧
      ∀ x, let F := Z.frame x
           let θ := youngPath a B n i Y x
           let s := F.packet (project P x) θ (Wb x)
           F.Fitted (Y x) ∧ 0 < Z.S x ∧ Crossing a.α τ Z.f i (Y x) (Z.S x) ∧
           Wb x 0 = strip φ ∧
           (∀ t ∈ Icc 0 (T b), EarlyEnergy.Cb 40 (Wb x t) A) ∧
           (∀ t ∈ Icc 0 (Z.S x), ∀ z, |Wb x t z - strip φ z| ≤ epsilon (L b i)^2) ∧
           s.Slow (a.tune 8) (L b i) (T b) ∧
           Track (T b) 6 (Wb x) (time (T b) (Wb x)) ∧
           TraceOrders a D V r (L b i) (Z.S x) s (U x (Z.S x)) ∧
           After a.α e κ K (packetRate a.α c) a.H C₀ (16*packetRate a.α c)
             a.C Dg Z.f (Z.S x) φ i (Y x) (project P x) θ (U x) ∧
           LateTrace a B β n l i x (Y x) F (project P x) (Wb x) (U x)

theorem Joint.late_start {X : Type*} [TopologicalSpace X] {t : X → ℝ} {U : X → Path}
    {S : ℝ} (h : Joint 1 (fun x s => U x (t x+(S-t x)*s))) :
    Continuous fun z : X × Point => U z.1 (t z.1) z.2 := by
  simpa only [mul_zero,add_zero] using h.start zero_le_one

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000 in
theorem trial_rows (a : Parameters)
    (hC₀ : 1 ≤ C₀) (hc : a.c ≤ 16*packetRate a.α c)
    (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V)
    (hj : Joins a c C' C₀ τ β φ l m A)
    (hp : Profiles a c C' C₀ τ β e κ K A Dg φ l m D V r) :
    ∃ H' : ℕ → ℝ, Monotone H' ∧ (∀ k, r k ≤ H' k) ∧
      ∀ᶠ b : ℝ in atTop, ∀ {first B M : ℝ} {cap : ℕ → ℝ} {n i : ℕ},
        0 < first → first ≤ 1 → L b 0 ^ (-TrialChoice.price a.α) ≤ first ^ a.α →
        0 < B → i < n → 2*(1+a.D) ≤ M →
        (∀ Y : Domain a.α b first c a.H cap → Stage b, FrameChain.Family Y →
          (∀ x, (Y x).admissible c a.H τ i) →
          ∃ P : C(Domain a.α b first c a.H cap × Icc 0 (T b),
            PreparedOld.Input a.α C₀ (L b i)), Selected a C' τ B n i m Y P) →
        OnRows a.α b first c a.H τ e κ K (packetRate a.α c) C₀ (16*packetRate a.α c)
          a.C Dg M φ cap (jetBudget a D) H'
          (rule a.lower a.upper B e K κ (packetRate a.α c) C' β φ n l) i a.lo a.hi := by
  obtain ⟨H',hm,hr,hH⟩ := prepared_high a D V r hC₀ hc hB hV
  refine ⟨H',hm,hr,?_⟩
  filter_upwards [hj,hp,eventually_all_L (EarlyEnergy.Stream.cb_epsilon (a.tune 8))]
    with b hjoin hcase he
  intro first B M cap n i hf hf' hwidth hB' hi hM hchoose Y hY had
  obtain ⟨P,hsel⟩ := hchoose Y hY had
  obtain ⟨Z,Wb,U,hb,hu,hdata⟩ := hcase hf hf' hwidth hB' hi hY had hsel
  let X := Domain a.α b first c a.H cap
  let θ := youngPath a B n i Y
  let g := fun x : X => U x (Z.S x)
  let s := fun x : X => (Z.frame x).packet (project P x) (θ x) (Wb x)
  have hslow (x : X) : (s x).Slow (a.tune 8) (L b i) (Z.S x) :=
    (hdata x).2.2.2.2.2.2.1.restrict (Z.endTime x).2
  have hg (x : X) : TraceOrders a D V r (L b i) (Z.S x) (s x) (g x) :=
    (hdata x).2.2.2.2.2.2.2.2.1
  have hjoin' (x : X) := (hg x).1
  have h₀ : Continuous (fun z : X × Point => g z.1 z.2) :=
    Joint.late_start (t := Z.S) (U := U) (S := T b) hu
  obtain ⟨E,hE,hseed⟩ := hsel.traces Z Wb g hb h₀ hslow hjoin'
  refine ⟨Z.f,Z.S,E,U,Z.frequency,Z.duration,fun x => (hdata x).2.2.1,
    fun x => (hseed x).2.1.terminal,hE,hu,?_⟩
  intro x W
  obtain ⟨hfit,hpos,hcross,hinit,hcb,hflat,hfull,htrack,ho,hlate,htrace⟩ := hdata x
  obtain ⟨hready,hsol,hbounds⟩ := hseed x
  have hphys := hready.physical (hslow x) (hjoin' x)
  have hhigh := hH (Z.frame x) (project P x) θ x (Wb x) (g x) (E x)
    (Z.physical_cont (EarlyEnergy.project_cont P) x) hsel.source hsol
    (fun k hk => ho.2 k ((hr k).trans hk))
  obtain ⟨hs,h₄,hgrad⟩ := early_low (Z.frame x) hphys hsol hbounds
  have h₉ := early_nine (Z.frame x) hphys hbounds D
  refine ⟨project P x,θ x,Wb x,⟨?_,fun t ht z _ => hflat t ht z,hs,h₉,hhigh,h₄,
    fun t ht z => (hgrad t ht z).trans hM⟩,hlate,?_⟩
  · intro t ht z
    exact (he i _ _ _ hbounds.control hsol.toRegular t ht 0
      (by change 0+2 ≤ (11:ℕ); decide)).val z
  intro hsw hng
  exact ⟨hng,hjoin hf hf' hwidth hB' hi had hsel x (Z.frame x) (Wb x) (E x) (U x)
    hfit hpos hcross.1.2 hsol.terminal hinit hcb hfull htrack hsol hbounds htrace hsw⟩

end GsqgSingular.MovingProfile
end
