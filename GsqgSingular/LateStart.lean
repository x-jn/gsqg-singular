/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartApplication
public import GsqgSingular.CarrierStripActual
public import GsqgSingular.PacketBudgetResidualWork

@[expose] public section

/-!
# Starting residual on the prescribed motion and every trial interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2600000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open StripTimes PacketBudget Filter Propagator
open Carrier Carrier.Lift

open Moving.Stretch (data finiteKernel)
open Carrier.Lift.Allowance (shellPath)

section
variable {α ε ω μ Q E H M l K d Δ B b₀ δ : ℝ} {φ χ : ℝ → ℝ}
    {p m : ℕ} {P : Moving} {G : Grid} {hK : 0 ≤ K}
    {f : ℝ → ℂ} {Z : Coeff}
    (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hχ : GraphKernel.Window χ)

theorem moving_evaluation (A : Motion (nextScale l) E) (b c : ℕ)
    (s : Solution α ε ω μ φ f p Z)
    (hu : TrailingCommutator (A.clock α b c) l α ε H M m p φ χ A.lam Z)
    (hd : 8 ≤ radius α 20 l)
    (hb : CutBound (grid H l) (radius α 30 l) 0 m (cap M l) (A.clock α b c).base B b₀)
    (hp' : 1 ≤ p)
    (hreal : ∀ a x y, (displacement p Z a (x,y) : ℂ) = polynomial p Z a x y) :
    MovingEvaluation (A.stretch α b c)
      (finiteKernel (data w hm hp) hχ (radius α 20 l))
      (shellPath (A.clock α b c) (grid H l) (cap M l) m s.regular)
      (cap_nonneg M l) (radius α 30 l) p (epsilon l) := by
  intro hloc hpure
  let D := finiteKernel (data w hm hp) hχ (radius α 20 l)
  have hD : KernelMatch D χ (radius α 20 l) α φ := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨U,hU,_,h⟩ := hu.residual (A.stretch α b c) (fun _ => rfl)
    hD hχ.one hd (cap_nonneg M l) hb hp' s.regular hreal hloc hpure
  exact ⟨U,hU,fun t x y => (h t x y).symm⟩

end

universe v

variable {α ε Q E H M c₀ Ω : ℝ} {φ χ : ℝ → ℝ} {m : ℕ} {D : coefficientData}

/-- The true capped-grid source in (pk:initial). The uniform threshold
precedes the carrier, linear solution, background, trial exterior data
and choice of observation. -/
theorem pk_initial (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hχ : GraphKernel.Window χ) (σ : Band.Scales (α-1) Ω ε)
    (I : LateGraph.Range) (b c i : ℕ) (U : ℝ)
    (hE : 0 < E) (hH : 0 ≤ H) (hM : 0 < M) (hc₀ : 0 < c₀)
    (hD : ∀ a, ∀ z ∈ Carrier.pairs (PacketBudget.degree (ballPower α m)), 0 ≤ D a z) :
    ∀ᶠ l : ℝ in atTop, InitialEstimate.{v} w hm hp hχ I E H M c₀ Ω U b c i D l := by
  let β := ballPower α m
  let p := PacketBudget.degree β
  have hp' : 1 ≤ p := (show 1 ≤ 2 by decide).trans (degree_ge β)
  obtain ⟨B,t,n,hB,_,hstd⟩ := I.standard (E := E) w hm hp b c hH hM (le_refl 0)
  let W := max 1 (B m * log 2)
  have hW : 1 ≤ W := le_max_left _ _
  have ha : B m * log 2 ≤ W := le_max_right _ _
  obtain ⟨C,C₂,C₃,hC,_,_,hcarrier⟩ :=
    Allowance.on_motion α Ω β w.bump m hD (zero_le_one.trans hW) (hB m).le
  have hscale := scale_bounds (E := E) w hm hp I b c i Ω U (B m) (B (m+1)) W C hc₀
  have hcomm := prescribed_trailing hp' σ w.bump hm hH hM.le hc₀ hE hD
  filter_upwards [hstd,hscale,tendsto_next.eventually hcarrier,hcomm] with
    l hstd hscale hcarrier hcomm
  intro A hf hc ρ B₀ d C₁ C₄ CQ F Z hw s r u V hV hu hz X _ _ O Bhat E₀ E₁ f P T
    hhat hsmall h₀ h₁
  obtain ⟨R,hs⟩ := hscale A hf hc
  have hgrid := hstd A hf
  have hb := hgrid.cells m 0 (Nat.zero_le _)
  have hb' := hgrid.cells (m+1) 0 (Nat.zero_le _)
  obtain ⟨_,_,hsh⟩ := hcarrier A b c hw
  obtain ⟨hmass,hfo⟩ := hsh (grid H l) (cap M l)
  have hout := hfo (cap_nonneg M l) (radius α 30 l) hb
  obtain ⟨_,_,hΩ,_,_,_,_,_,_,_,hsize,_,hfreq,hreal,_⟩ := hw
  have hz₀ (j : ℕ) : Z j 0 = 0 :=
    by_contra fun hne => (hfreq j 0 hne).2.2.1 rfl
  have hclock : c₀ * nextScale l ≤ P.h * P.S :=
    (mul_le_mul_of_nonneg_right hc A.positive.le).trans_eq (A.growth_duration α b c).symm
  have hd := hcomm P A.lam A.B A.law hΩ (Principal.terminal A b c α).le
    hclock Z r s.regular hz₀ hreal hsize χ hχ.smooth.continuous.measurable
    hχ.bound hχ.one (fun x hx => le_of_not_ge fun hx' => hx (hχ.zero x hx'))
  have hmoving := moving_evaluation w hm hp hχ A b c s hd hs.cutoff hb hp' hreal
  exact seed_source w hm hp hχ I A b c hf hs (hB _).le (hB _).le hW ha hC hb hb'
    hΩ hp' s r hmass.1 hout hmoving u V hV hu hz O Bhat E₀ E₁ f hhat hsmall h₀ h₁

end GsqgSingular.LateStart
