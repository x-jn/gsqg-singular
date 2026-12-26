/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungRecovery
public import GsqgSingular.PreparedYoungStage
public import GsqgSingular.PreparedYoungVector
public import GsqgSingular.Horizontal.LatticeSynthesis

@[expose] public section

/-!
# Recovery on the physical slab and on the horizontal graph lattice
-/

noncomputable section
open Set Filter Real
open scoped ComplexConjugate

namespace GsqgSingular.PreparedYoung
open Horizontal.Capped (Grid phase)
open PacketBudget (radius boxSize)
open StripTimes (q)
open TrialUpdate (Trials packetRate)

theorem phase_change (G : Grid) (n : ℤ) (a x : ℝ) :
    phase G n (a*x) = PreparedOld.phase (mesh G a) n x := by
  rw [phase,PreparedOld.phase,mesh_freq,mul_left_comm,mul_assoc]

variable {X : Type*} [TopologicalSpace X] {a : X → Path}
    {T α lo hi C A c l J : ℝ} {m : ℕ}

def SingleCell (α J l freqX : ℝ) (f : Field) : Prop :=
  let G := packetGrid J l
  let d := radius α 20 l
  let h := mesh G freqX
  let D := boxSize α l
  0 < h ∧ 4*D < 2*π/h ∧
    (∀ (n : ℤ) (Y : ℂ), mode α d h f n (-Y) = mode α d h f (-n) Y) ∧
    (∀ y : ℝ, 1/2 ≤ |y| → |y| ≤ 3/2 →
      (∀ n : ℤ, conj (mode α d h f n y) = mode α d h f (-n) y) ∧
      (∀ x : ℝ, HasSum (fun n : ℤ => mode α d h f n y * phase G n (freqX*x))
        (∑' n : ℤ, (potential α d f (x+n*(2*π/h), y) : ℂ))) ∧
      (∀ x : ℝ, |x| ≤ 2*D →
        HasSum (fun n : ℤ => mode α d h f n y * phase G n (freqX*x))
          (potential α d f (x,y) : ℂ)))


theorem Source.cell (hs : Source c l T a) (ha : 1 < α) (hb : α < 2)
    (hr : Room α lo C A c l m) {freqX : ℝ} (hp : 0 < freqX)
    (hh : 4*boxSize α l < 2*π/mesh (packetGrid J l) freqX)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    SingleCell α J l freqX (a x t) := by
  have hi := hs.1.1 x _ ht
  obtain ⟨he,hn,hf,_⟩ := hs.2 x _ ht
  have hv := mesh_pos (packetGrid J l) hp
  have hd := hr.2.1
  refine ⟨hv,hh,fun n Y => mode_even _ _ _ hn he Y n,?_⟩
  intro y hy hy'
  refine ⟨mode_conj ha hb hd hn hy hy' _,?_,?_⟩
  · intro X₁
    simp_rw [phase_change]
    exact mode_periodization ha hb hd hi hn hf hy hy' hv _
  · intro X₁ hX
    simp_rw [phase_change]
    exact mode_inversion ha hb hd hi hn hf hy hy' hv
      (by linarith only [hr.2.2.1,PacketBudget.box_large ha l]) hh hX


open Scales FrameChain

/-- The complete moving young input for every admissible trial, including
the zero harmonic, the inverse time through the whole constant extension,
and equality to one physical copy on the full comparison slab. -/
theorem prepared (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hJ : 1 ≤ J) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (Cₘ : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c J → Stage b), Family y →
    (∀ z, (y z).admissible c J τ i) →
      let a := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      let r := 16*packetRate α c
      let l := L b i
      Room α lo Cₘ (StripTimes.exponent α) r l m ∧ Source r l (Scales.T b) a ∧
      (∀ z, ∀ t ∈ Icc 0 (Scales.T b), Accurate α (radius α 20 l) (radius α 25 l) (a z t)) ∧
      ∀ f ∈ Icc lo hi, Joined α f Cₘ c J τ b m i y a ∧
        ∀ z, ∀ t ∈ Icc 0 (Scales.T b),
          SingleCell α J l (TimeChange.freq f (Scales.T b) (y z).F.g t) (a z t) := by
  filter_upwards [trial_preparation ha hu hc hJ ht ht' hlo hhi Cₘ m,
    eventually_all_L (packet_period (zero_le_one.trans hJ) α)]
    with b hs hp first hf W B n i y hy had
  obtain ⟨hr,hs',hjoin⟩ := hs first hf W B n i y hy had
  refine ⟨hr,hs',fun z _ h => hs'.accurate ha hu hr z h,?_⟩
  intro f hfm
  refine ⟨(hjoin f hfm).1,?_⟩
  intro z t h
  obtain ⟨h₁,h₂⟩ := (hjoin f hfm).2 z t h
  have hl := L_pos b i
  have hf' := (show 0 < lo/(L b i)^2 by positivity).trans_le h₁
  exact hs'.cell ha hu hr hf' (hp i _ hf' h₂) z h

end GsqgSingular.PreparedYoung

