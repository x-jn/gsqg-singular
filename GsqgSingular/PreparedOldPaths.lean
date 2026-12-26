/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLocalized
public import GsqgSingular.PreparedOldStable

@[expose] public section

/-!
# Simultaneous estimates for a compact set of times

The threshold precedes the domain of the trial, the time interval
and the data. In particular the same threshold applies to physical
time and to the left-extended inverse clock.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open StripTimes PacketBudget Causal.Exterior

variable {α C₀ C H lo l : ℝ} {m : ℕ} {X Y : Type} [TopologicalSpace X]

/-- Quantitative spatial assertions for the very same stream function. -/
def Prepared (C H lam : ℝ) (m : ℕ) (P : Input α C₀ l) : Prop :=
  ContDiff ℝ ∞ (stream C H lam P) ∧
  (∀ z, stream C H lam P (-z) = stream C H lam P z) ∧
  (∀ y, Function.Periodic (fun x => stream C H lam P (x,y)) (2*π/(spacing H l lam))) ∧
  (∀ n, ContDiff ℂ ∞ (coeff C H lam P n)) ∧
  (∀ n, 2*cutoff α C C₀ l ≤ |lam*(grid H l).freq n| → coeff C H lam P n = 0) ∧
  (∀ n y, coeff C H lam P n (y:ℝ) = ((grid H l).period:ℂ)⁻¹ *
    ∫ x in (grid H l).cell, Horizontal.Capped.phase (grid H l) (-n) x *
      (stream C H lam P (x/lam,y):ℂ)) ∧
  OldField.Solenoidal (speed C H lam P) ∧
  (∀ n ≤ m, ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
    ‖iteratedFDeriv ℝ n (speed C H lam P) z - iteratedFDeriv ℝ n (coord P []) z‖ ≤
      exp (-50000*mass C l)) ∧
  (∀ n ≤ m, ∀ z : Point,
    ‖iteratedFDeriv ℝ n (localized C H lam P) z‖ ≤ physicalPower α C l)

theorem spatial (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      lo/l^2 ≤ lam → lam ≤ exp ((2*H+1)*l) → Prepared C H lam m P := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [stream_shape ha hu hH hC hC₀,
    scale_choice ha hu hH hC hg 0,field_close ha hu hH hC hC₀ m,
    localized_estimate ha hu hH hC hC₀ hlo m,eventually_gt_atTop 0]
    with l hs hsc hclose he hl P lam hmin hmax
  have hp := (show 0 < lo/l^2 by positivity).trans_le hmin
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hs P lam hp
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,solenoidal H hsc.2.2.1.pos hp P,
    hclose P lam hp hmax (coord P []) (fun _ _ => rfl),he P lam hmin hmax⟩

def Spectrum (C H : ℝ) (P : Y → Input α C₀ l) (L : Y → ℝ) : Prop :=
  let E := gradientPeak (degree C l) (cells H l) (cutoff α C C₀ l) L (fun y => data (P y))
  Summable E ∧ (∑' n, E n) ≤ upperPower α C l ∧
    ∀ y n, ∀ z : ℂ, ‖z‖ ≤ 2 →
      |L y*(grid H l).freq n| * ‖coeff C H (L y) (P y) n z‖ +
        ‖deriv (coeff C H (L y) (P y) n) z‖ ≤ E n

def Paths (C H : ℝ) (m : ℕ) (P : X → Y → Input α C₀ l) (L : X → Y → ℝ) : Prop :=
  (∀ x y, Prepared C H (L x y) m (P x y)) ∧
  (∀ x, Spectrum C H (P x) (L x)) ∧
  (∀ x i j, ∀ w : ℤ → ℝ,
    (∀ v, Summable fun n => w n * distance C H P L i j x v n) ∧
    Tendsto (fun v => ∑' n, w n * distance C H P L i j x v n) (𝓝 x) (𝓝 0)) ∧
  (∀ x n, ∀ K : Set Point, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ v in 𝓝 x, ∀ y z, z ∈ K →
      ‖iteratedFDeriv ℝ n (localized C H (L v y) (P v y)) z -
         iteratedFDeriv ℝ n (localized C H (L x y) (P x y)) z‖ < ε)

theorem Paths.grad {P : X → Y → Input α C₀ l} {L : X → Y → ℝ}
    (h : Paths C H m P L) (x : X) :
    Tendsto (fun v => ∑' n, distance C H P L 0 0 x v n) (𝓝 x) (𝓝 0) := by
  simpa only [one_mul] using (h.2.2.1 x 0 0 (fun _ => 1)).2

theorem paths (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [CompactSpace V] [Nonempty V] (P : U → V → Input α C₀ l) (L : U → V → ℝ),
      Continuous (Function.uncurry P) → Continuous (Function.uncurry L) →
      (∀ x y, L x y ∈ Icc (lo/l^2) (exp ((2*H+1)*l))) → Paths C H m P L := by
  have hg := zero_lt_one.trans_le (const_ge hC₀)
  filter_upwards [spatial ha hu hH hC hC₀ hlo m,field0 ha hu hH hC hC₀ hlo,
    scale_choice ha hu hH hC hg 0,eventually_gt_atTop 0]
    with l hs hE hsc hl U V hU hV hV' hV₀ P L hp hL hmin
  have hlo' : 0 < lo/l^2 := by positivity
  have hΞ : 0 < cutoff α C C₀ l := hsc.2.2.1.pos
  refine ⟨fun x y => hs _ _ (hmin x y).1 (hmin x y).2,
    fun x => hE (L x) (fun y => (hmin x y).1) (fun y => (hmin x y).2) (P x),
    fun x i j w => weighted_stable ha hC₀ hsc.1 hp hL H hΞ hlo'
      (fun u y => (hmin u y).1) w i j x,?_⟩
  intro x n K hK ε hε
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p : U → (V × K) → Input α C₀ l := fun u y => P u y.1
  let r : U → (V × K) → ℝ := fun u y => L u y.1
  let z : U → (V × K) → Point := fun _ y => ↑y.2
  have hc : Continuous (fun b : U × V × K => (b.1,b.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hz : Continuous (fun b : U × V × K => z b.1 b.2) :=
    continuous_subtypeVal.comp continuous_snd.snd
  filter_upwards [speed_uniform (U:=p) (L:=r) (z:=z) ha hC₀ hsc.1 (hp.comp hc)
    (hL.comp hc) hz H hΞ hlo' (fun u y => (hmin u y.1).1)
    PreparedYoung.window_smooth n x hε] with v hv y a ha'
  exact hv (y,⟨a,ha'⟩)

end GsqgSingular.PreparedOld
