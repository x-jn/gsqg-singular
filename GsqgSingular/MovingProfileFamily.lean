/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileClosure
public import GsqgSingular.MovingProfileCriteria

@[expose] public section

/-! # Selection on all physical rows simultaneously -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TimeChange (freq longitudinal transverse)
open StripTimes (epsilon nextScale)
open PacketBudget (radius)
open GraphLevel (signedDensity scalarPath Admissible Event)
open OldFlow (Crossing NextGraph)
open OldField (strip)
open TrialInitial (High Bounded)
open StripMollify (Slice)
open TrialUpdate (Domain)
open TrialChoice (Unscaled central Selects)

variable {α R e lo hi κ K b first c C τ c₀ C₀ c₁ m D M f a : ℝ} {φ : ℝ → ℝ}
  {i : ℕ} {p : Stage b} {J H' cap : ℕ → ℝ} {U E Wb : Path}

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000 in
theorem selects (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hκ : 0 < κ) (hK : 0 ≤ K) :
    ∃ cA CA M₀ : ℝ, 0 < cA ∧ 0 < CA ∧ 0 < M₀ ∧
      ∀ {d : WaveBounds} {c C τ c₀ C₀ c₁ m D : ℝ},
      d.good → d.lo = lo → d.hi = hi → d.shear = baseSpeed α φ →
      d.lower ≤ cA → CA ≤ d.upper → 0 < c → 1 ≤ C → 0 < τ → τ ≤ 1 →
      0 < c₀ → 1 ≤ C₀ → 0 < c₁ → 0 < m → 1 ≤ D →
      ∀ᶠ b : ℝ in atTop, ∀ {first M : ℝ} {cap J H' : ℕ → ℝ}
      {r : ℕ → Domain α b first c C cap → Stage b → ℝ → Path → Prop} {i : ℕ},
      M₀ ≤ M → OnRows α b first c C τ e κ K c₀ C₀ c₁ m D M φ cap J H' r i lo hi →
      Selects d τ c₀ M J H' r i := by
  obtain ⟨cA,CA,M₀,hcA,hCA,hM₀,h⟩ := row_closure ha hu s hp hlo hhi hκ hK
  refine ⟨cA,CA,M₀,hcA,hCA,hM₀,?_⟩
  intro d c C τ c₀ C₀ c₁ m D hd h₁ h₂ h₃ h₄ h₅ hc hC ht ht' h₀ hC₀ hc₁ hm hD
  filter_upwards [h hd h₁ h₂ h₃ h₄ h₅ hc hC ht ht' h₀ hC₀ hc₁ hm hD,
    stage_late hd ha hu hc hC ht ht' h₀,eventually_all_L (cutoff_lower ha hu)]
    with b hn hs hcut
  intro first M cap J H' r i hM hx y hy had
  obtain ⟨f,a,V,U,hf,hc',hcross,hjoin,hV,hU,hpnt⟩ := hx y hy had
  let X := Domain α b first c C cap
  let W := fun x : X => splice (a x) (V x) (U x)
  have hI (x : X) : a x ∈ Ioo 0 (T b) :=
    ⟨(hs i (y x) (had x) f (by rw [h₁,h₂]; exact hf) _ (hcross x)).1,(hcross x).1.2⟩
  have hW : Joint (T b) W := by
    apply joint_join hc' hI hjoin
    · rw [show (fun x t => V x (t*a x)) = (fun x t => V x (a x*t)) by
        funext x t; rw [mul_comm]]
      exact hV
    · rw [show (fun x t => U x (a x+t*(T b-a x))) =
          (fun x t => U x (a x+(T b-a x)*t)) by funext x t; rw [mul_comm]]
      exact hU
  have hall (x : X) : Unscaled b M J (W x) ∧ High (L b i) H' J (W x 0) ∧
        (⟨f,central α b i (W x),0⟩ : Wave).next d α τ c₀ i (y x) ∧ r i x (y x) f (W x) := by
    obtain ⟨O,θ,Wb,⟨hdif,hslow,hs₁,h₉,hhigh,hr,hgrad⟩,
      ⟨μ,u,Z,F,hw,hj,hpos,A,he,hg,hlocal,hθ,hres,hs₂,hr'⟩,hmore⟩ := hpnt x
    obtain ⟨hun,hH,hwave,_,hsw,hg'⟩ := (hn i (y x) (had x) f hf).2 O
      (hcross x) hw hj hpos A (hjoin x) he hdif hslow hg hlocal hθ hres hs₁ hs₂ h₉ hhigh
      (hW.section_time x) hr hr' hM hgrad
    exact ⟨hun,hH,hwave,hmore hsw hg'⟩
  exact ⟨fun _ => f,W,fun x => (hall x).1,fun x => (hall x).2.1,
    hW.start (T_pos b).le,family_central ha hu (hcut i) hW (fun x => (hall x).1),
    fun x => (hall x).2.2.1,fun x => (hall x).2.2.2⟩

end GsqgSingular.MovingProfile
end
