/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPhysical
public import GsqgSingular.EarlyProfileMoving
public import GsqgSingular.EarlyProfilePhysical
public import GsqgSingular.EarlyProfileClock

@[expose] public section

/-!
# Inserting the moving frame

Every path-dependent quantity is taken from a single stretching frame.
The upper bound H on the strain and both fixed frequency bounds are
chosen before the lower threshold for the parent size.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff NNReal
namespace GsqgSingular.EarlyEnergy
open StripTimes (q q_pos q_ge_one nextScale tendsto_q)
open PacketBudget (radius)
open MovingFrame (Frame Mat)
open FirstStretch (Box)
open TimeChange (longitudinal transverse speed)
open EarlyProfile (frequencyExponent)

structure FrameData (p : Tuning) (H lo hi l : ℝ) where
  T : ℝ
  P : ℝ
  c : ℝ
  τ : ℝ
  S : ℝ
  f : ℝ
  N : ℝ → Mat
  F : Frame T N
  b : ℝ → ℝ
  data : TimeChange.Data T P c H τ l (nextScale l) (q l) F b
  frequency : f ∈ Icc lo hi
  time : S ∈ Icc 0 T
  join : TimeChange.freq f T F.g S = q l ^ StripTimes.exponent p.α
  cont : ContinuousOn N (Icc 0 T)
  bound : ∀ r ∈ Icc 0 T, Box (N r) (H*P)

namespace FrameData

variable {p : Tuning} {H lo hi l : ℝ}

def stream (d : FrameData p H lo hi l) (Wb : Path) (O Y : Velocity) : Stream :=
  ⟨longitudinal d.F,transverse d.F,speed p.α (q l*d.P) d.T d.F.g,Wb,O,Y⟩

theorem positive (d : FrameData p H lo hi l) (Wb : Path) (O Y : Velocity)
    (t : ℝ) (ht : t ∈ Icc 0 d.S) : 0 ≤ (d.stream Wb O Y).ν t :=
  (TimeChange.speed_pos p.α (mul_pos (q_pos _) (zero_lt_one.trans_le d.data.scale))
    (d.F.positive _ (right_mem_Icc.mpr (d.time.1.trans d.time.2)))
    (d.F.positive _ (Icc_subset_Icc_right d.time.2 ht))).le

theorem clock (hlo : 0 < lo) (hhi : lo ≤ hi) (hH : 1 ≤ H)
    (hG : p.G = ((p.m:ℝ)+1)*(frequencyExponent H hi lo+1)) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ Wb O Y,
      ∃ k : Clock, k.T = d.S ∧ (d.stream Wb O Y).Calibrated p l k := by
  filter_upwards [EarlyProfile.physical_clock p.lower p.upper hlo hhi hH p.m]
    with l h d Wb O Y
  obtain ⟨k,hT,hN,hP,hS,hχ,_,hc⟩ :=
    h d.data d.frequency d.time d.join d.cont d.bound
  refine ⟨k,hT,?_,hN,hP,hS,hχ,?_,?_⟩
  · rw [hT]
    exact d.time.2.trans d.data.time
  · intro t ht
    rw [hT] at ht
    rw [Tuning.A,hG]
    exact (hc _ ht).1
  intro t ht
  rw [hT] at ht
  exact (hc _ ht).2

structure ScaleReady (p : Tuning) (H hi l : ℝ) : Prop where
  ready : p.Ready l
  strain : 4*H ≤ q l
  cost : ∀ f : ℝ, f ≤ hi → f*l^2 ≤ q l
  support : p.d l + q l ^ p.V ≤ p.R l
  edge : 1 ≤ edgeRadius p.α l
  inner : p.R l + p.d l + q l ^ p.V < edgeRadius p.α l

theorem scale_ready (p : Tuning) (H hi : ℝ) :
    ∀ᶠ l : ℝ in atTop, ScaleReady p H hi l := by
  filter_upwards [p.ready, EarlyProfile.radii_budget p.lower p.upper p.V,
    EarlyProfile.scalar_scales p.α p.D 1 H hi] with l hr hd hc
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hd
  exact ⟨hr,hc.2.1,hc.2.2.2.2,h₁,h₂,h₃⟩

theorem ScaleReady.room (h : ScaleReady p H hi l) :
    p.R l ≤ 2 * edgeRadius p.α l := by
  have hP := Real.rpow_pos_of_pos (q_pos l) p.V
  linarith only [h.inner,h.edge,h.ready.d₁,hP]

theorem shear (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) (Wb : Path) (O Y : Velocity)
    (t : ℝ) (ht : t ∈ Icc 0 d.S) : |(d.stream Wb O Y).shear t| ≤ q l ^ 3 := by
  have hc := EarlyProfile.frame_controls p.lower p.upper d.data
    (hlo.trans_le d.frequency.1) (q_ge_one _) (h.cost _ d.frequency.2) d.time d.join
    h.strain d.cont d.bound
  have he := hc.2.2.2.1 _ ht
  rw [Real.norm_eq_abs, EarlyProfile.coefficientCap,
    Real.coe_toNNReal _ (pow_nonneg (q_pos l).le _)] at he
  exact he

def speedBound (p : Tuning) (l : ℝ) : ℝ≥0 :=
  let K : ℝ≥0 := ⟨p.B₀ l,(oldRate_pos _ _ _).le⟩
  let J : ℝ≥0 := ⟨p.Y l,(traceRate_pos _ _ _).le⟩
  let A : ℝ≥0 := ⟨p.D,p.slow₀⟩
  let v := EarlyProfile.coefficientCap (q l)
  2*v + v + (1 * EarlyProfile.responseConstant p.lower (4*A) + 2*K + 2*J)

def traceBound (p : Tuning) (l : ℝ) : ℝ≥0 :=
  let G : ℝ≥0 := ⟨p.Y l + p.D,add_nonneg (traceRate_pos _ _ _).le p.slow₀⟩
  2 * G

abbrev FlowBounds (d : FrameData p H lo hi l) (Wb : Path) (O Y : Velocity)
    (g : Field) : Prop :=
  EarlyProfile.Bounds d.S (speedBound p l) 1 EarlyProfile.cutoffConstant (traceBound p l)
    (EarlyProfile.cutoff (edgeRadius p.α l)) (EarlyKernel.kc p.α (p.d l) (EarlyKernel.εc p.α (p.M l)))
    (EarlyProfile.earlyInput p.α (p.d l) (longitudinal d.F) (transverse d.F)
      (speed p.α (q l*d.P) d.T d.F.g) Wb O Y g)

/-- All low-order constants can be chosen from the high-order bounds.
They are the same for every frame at this fixed size. -/
theorem construct (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) {Wb : Path} {O Y : Velocity} {g : Field}
    (a : (d.stream Wb O Y).Physical p l d.S g) :
    d.FlowBounds Wb O Y g ∧ ∃ W : Path, (d.stream Wb O Y).Solution p l d.S g W := by
  let K : ℝ≥0 := ⟨p.B₀ l,(oldRate_pos _ _ _).le⟩
  let J : ℝ≥0 := ⟨p.Y l,(traceRate_pos _ _ _).le⟩
  let A : ℝ≥0 := ⟨p.D,p.slow₀⟩
  let G : ℝ≥0 := ⟨p.Y l + p.D,add_nonneg (traceRate_pos _ _ _).le p.slow₀⟩
  have hm := p.order
  have h₁ : 1 ≤ p.m := by omega
  have h₂ : 2 ≤ p.m+1 := by omega
  have hf := hlo.trans_le d.frequency.1
  have hr := h.support.trans h.room
  have hd := zero_lt_one.trans_le h.ready.d₁

  obtain ⟨hflow,W,hw,hg,he,hv,_,hs,ht,hdt,hf',hu,hsrc,hcompact⟩ :=
    EarlyProfile.frame_transport (K := K) (J := J) (A := A) (G := G)
      (Wb := Wb) (O := O) (Y := Y) (g := g) (m := p.m)
      p.lower p.upper d.data hf (q_ge_one _) (h.cost _ d.frequency.2) d.time d.join h.strain
      d.cont d.bound h.edge hd (p.M l)
      a.old (fun _ h₀ j => ((a.old_cb h₀ j).restrict h₁).bound)
      a.young (fun _ h₀ j => ((a.young_cb h₀ j).restrict h₁).bound)
      a.oldOdd a.youngOdd (fun _ h₀ x hx => a.youngX _ h₀ x (hr.trans_lt hx))
      a.slow a.slowEq (fun _ h₀ => ((a.slow_cb h₀).restrict h₂).bound)
      (a.slowRange.range _ (left_mem_Icc.mpr d.time.1)) a.slowEven a.slowZero a.joinReg
      ((a.join_cb d.time.1).restrict h₁).bound a.joinRange a.joinEven a.joinZero
      (fun x hx => a.joinX x (h.room.trans_lt hx))
  exact ⟨hflow,W,⟨hu,hsrc,hcompact,ht,hf'⟩,hw,hg,he,hv,hs,hdt⟩

theorem solution (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) {Wb : Path} {O Y : Velocity} {g : Field}
    (a : (d.stream Wb O Y).Physical p l d.S g) :
    ∃ W : Path, (d.stream Wb O Y).Solution p l d.S g W :=
  (d.construct h hlo a).2

/-- Only C¹ regularity is required of the competing solution. In
particular a higher-order estimate cannot select a different profile. -/
theorem unique (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) {Wb W Z : Path} {O Y : Velocity} {g : Field} {n : ℕ}
    (a : (d.stream Wb O Y).Physical p l d.S g)
    (hw : (d.stream Wb O Y).Solution p l d.S g W)
    (hz : EarlyProfile.Admissible d.S Z)
    (hs : EarlyProfile.Spatial d.S (n+1) Z)
    (ht : EarlyProfile.Transport d.S ((d.stream Wb O Y).vel p l Z) Z)
    (hg : Z d.S = g) :
    EqOn W Z (Icc 0 d.S) := by
  have hf := (d.construct h hlo a).1
  exact (hf.profile_unique hw.range hw.profile hw.transport hw.terminal).trans
    (hf.profile_unique hz hs ht hg).symm

end FrameData

end GsqgSingular.EarlyEnergy
