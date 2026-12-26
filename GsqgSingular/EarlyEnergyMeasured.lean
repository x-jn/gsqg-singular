/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyMaterial
public import GsqgSingular.EarlyEnergyPrepared

@[expose] public section

/-!
# Measured exterior velocities on any confirmed prefix

The preparation takes place on the whole physical interval. Its
comparison with the true field is pointwise in time. In particular
the background residual is available after the early joining time
on any interval where the measured velocities have been confirmed.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy.FrameData
open PacketBudget (boxSize)
open StripTimes (width)
open BareGlue (accurate Track)
open UniformDecay (time)

variable {p : Tuning} {H lo hi C₀ c₁ l t : ℝ} {i : ℕ}
  {d : FrameData p H lo hi l} {P : ℝ → PreparedOld.Input p.α C₀ l}
  {θ W Wb : Path} {g : Field} {V : Velocity}

structure Whole (d : FrameData p H lo hi l) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (θ : Path) : Prop where
  old : Old.Data p H d.T P d.lam
  young : Young.Data p l d.T θ
  large : 2 ≤ width p.α l
  number : 2 ≤ StripTimes.q l
  room : 2*width p.α l ≤ boxSize p.α l
  slow : 128*p.D ≤ exp (1000*p.M l)
  upper : ∀ t ∈ Icc 0 d.T, d.lam t ≤ exp ((2*H+1)*l)

theorem whole
    (hH : 1 ≤ H) (hlo : 0 < lo) (hC₀ : 1 ≤ C₀)
    (hc : p.c ≤ c₁) (hB : 2003+4*p.C ≤ p.B) (hV : 3 ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X], ∀ d : FrameData p H lo hi l,
      ∀ P : ℝ → PreparedOld.Input p.α C₀ l, ContinuousOn P (Icc 0 d.T) →
      ∀ a : X → Path, PreparedYoung.Source c₁ l d.T a → ∀ x, d.Whole P (a x) := by
  filter_upwards [Old.data (zero_le_one.trans hH) hC₀ hlo hB,
    p.ready,Young.budget p hc hV,frequencies_full p H hi hlo,
    Stream.glue_room p,Stream.material_room p]
    with l ho hd hy hf hr hm
  intro X _ d P hP a ha x
  exact ⟨ho d.T P d.lam hP d.lam_cont_full (hf d),
    Young.of_source ha hd.d₁ hV hy x le_rfl,hr.1,hr.2.1,hr.2.2,hm,fun t ht => (hf d t ht).2⟩

def Close (d : FrameData p H lo hi l) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (V : Velocity) (i : ℕ) (t : ℝ) : Prop :=
  ∀ n ≤ i, ∀ x : Point, |x.1| ≤ boxSize p.α l → |x.2| ≤ 2 →
    ‖iteratedFDeriv ℝ n (PreparedOld.speed p.C H (d.lam t) (P t)) x -
      iteratedFDeriv ℝ n (V t) x‖ ≤ exp (-50000*p.M l)

theorem Whole.comparison (h : d.Whole P θ) (ht : t ∈ Icc 0 d.T)
    (hv : ContDiff ℝ ∞ (V t)) (hc : d.Close P V i t) :
    (d.packet P θ Wb).ComparisonAt p l t V (Young.actual p l θ) i :=
  compare_of_close h.old h.young ht (fun _ _ _ => (hv.of_le (by simp)).contDiffAt) hc

theorem packet_wind (d : FrameData p H lo hi l) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (θ Wb : Path) (V : Velocity) (t : ℝ) (hv : ContDiff ℝ ∞ (V t)) :
    ContDiff ℝ (6:ℕ) ((d.packet P θ Wb).wind V t) := by
  have h : ContDiff ℝ (6:ℕ)
      (EarlyProfile.affine (TimeChange.longitudinal d.F) (TimeChange.transverse d.F) t) :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk contDiff_const
  exact h.add (hv.of_le (by simp))

theorem Whole.profile (h : d.Whole P θ)
    (hw : (d.packet P θ Wb).Solution p l d.S g W)
    (he : (d.packet P θ Wb).EarlyBounds p l d.S W i)
    (hi : 6 ≤ i) (ht : t ∈ Icc 0 d.S)
    (hv : ContDiff ℝ ∞ (V t)) (hc : d.Close P V i t) :
    let s := d.packet P θ Wb
    accurate p.α (p.d l) (s.ν t) (width p.α l) (p.M l)
      (s.wind V t + Young.unmasked p l θ t) (W t) (s.dt p l W t) := by
  have ht' := Icc_subset_Icc_right d.time.2 ht
  exact he.material hw hi ht (h.comparison ht' hv hc) (StripTimes.width_pos _ _) h.room
    ((d.packet_wind P θ Wb V t hv).add ((h.young.smooth t ht').of_le (by simp)))
    (fun x _ hx => h.young.core _ ht' x hx)

theorem Whole.background (h : d.Whole P θ)
    (hw : (d.packet P θ Wb).Slow p l d.T)
    (hb : Track d.T 6 Wb (UniformDecay.time d.T Wb))
    (hT : 0 < d.T) (hi : 6 ≤ i) (ht : t ∈ Icc 0 d.T)
    (hv : ContDiff ℝ ∞ (V t)) (hc : d.Close P V i t) :
    let s := d.packet P θ Wb
    accurate p.α (p.d l) (s.ν t) (width p.α l) (p.M l)
      (s.wind V t) (Wb t) (UniformDecay.time d.T Wb t) :=
  hw.material ht hi (h.comparison ht hv hc) h.slow h.room
    (d.packet_wind P θ Wb V t hv) (hb.rate ht) (hw.time hT ht)

end GsqgSingular.EarlyEnergy.FrameData
