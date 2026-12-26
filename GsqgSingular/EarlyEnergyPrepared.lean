/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergy
public import GsqgSingular.EarlyEnergyFrequency
public import GsqgSingular.EarlyEnergyOld
public import GsqgSingular.EarlyEnergyYoung

@[expose] public section

/-!
# The early profile with the actual prepared exterior fields

The old datum is the projected field on the large square. The young
datum is a single L¹ history, with its physical, unfiltered velocity.
Both the unconditional bounds and the residual on any realized prefix
hold for the same profile.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.EarlyEnergy
open PacketBudget (boxSize)

theorem AtPoint.restrict {f : Field} {x : Point} {m n : ℕ} {B : ℝ}
    (hf : AtPoint m x f B) (hn : n ≤ m) : AtPoint n x f B :=
  ⟨hf.reg.of_le (by exact_mod_cast hn),hf.nonneg,fun w hw => hf.bound w (hw.trans hn)⟩

namespace FrameData
variable {p : Tuning} {H lo hi C₀ c₁ l : ℝ} {i : ℕ}
  {d : FrameData p H lo hi l} {P : ℝ → PreparedOld.Input p.α C₀ l}
  {θ W Wb : Path} {g : Field} {V : Velocity}

def packet (d : FrameData p H lo hi l) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (θ Wb : Path) : Stream :=
  d.stream Wb (Old.field p H P d.lam) (Young.field p l θ)

structure Prepared (d : FrameData p H lo hi l) (P : ℝ → PreparedOld.Input p.α C₀ l)
    (θ : Path) : Prop where
  old : Old.Data p H d.S P d.lam
  young : Young.Data p l d.S θ

theorem Prepared.physical (h : d.Prepared P θ)
    (hb : (d.packet P θ Wb).Slow p l d.S) (hg : Stream.Joining p l d.S Wb g) :
    (d.packet P θ Wb).Physical p l d.S g :=
  ⟨hb,h.old.physical,h.young.physical,hg⟩

theorem Prepared.compare (h : d.Prepared P θ) (hi : i ≤ p.m)
    {t : ℝ} (ht : t ∈ Icc 0 d.S)
    (hv : EqOn (Causal.Exterior.coord (P t) []) (V t) (Causal.Exterior.box (boxSize p.α l))) :
    (d.packet P θ Wb).ComparisonAt p l t V (Young.actual p l θ) i :=
  ⟨fun x hx hband j => (h.old.comparison t ht (V t) hv x hx hband j).restrict hi,
    h.young.comparison t ht⟩

theorem compare_of_close {S t : ℝ}
    (ho : Old.Data p H S P d.lam) (hy : Young.Data p l S θ) (ht : t ∈ Icc 0 S)
    (hv : ∀ x ∈ strip (boxSize p.α l), |x.2| ≤ 2 → ContDiffAt ℝ i (V t) x)
    (hc : ∀ n ≤ i, ∀ x : Point, |x.1| ≤ boxSize p.α l → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ n (PreparedOld.speed p.C H (d.lam t) (P t)) x -
        iteratedFDeriv ℝ n (V t) x‖ ≤ exp (-50000*p.M l)) :
    (d.packet P θ Wb).ComparisonAt p l t V (Young.actual p l θ) i := by
  refine ⟨?_,hy.comparison t ht⟩
  intro x hx hb j
  have hy : |x.2| ≤ 2 := by linarith only [hb.2]
  have hs := (PreparedOld.solenoidal H ho.cutoff (ho.freq t ht) (P t)).smooth
  exact AtPoint.of_mask hb
    (fun y h₁ h₂ => PreparedOld.localized_core p.C H (d.lam t) (P t) y
      (by linarith) (by linarith)) (hv x hx hy) (hs.of_le (by simp)).contDiffAt
    (fun n hn => hc n hn x hx hy) j

theorem Prepared.residual (h : d.Prepared P θ) (hi : i ≤ p.m)
    (he : (d.packet P θ Wb).EarlyBounds p l d.S W i)
    {t : ℝ} (ht : t ∈ Icc 0 d.S)
    (hv : EqOn (Causal.Exterior.coord (P t) []) (V t) (Causal.Exterior.box (boxSize p.α l))) :
    let r := (d.packet P θ Wb).residual p l W V (Young.actual p l θ) t
    localCb i (boxSize p.α l) r + localSobolev i (boxSize p.α l) r ≤ exp (-250*p.M l) :=
  he.combined ht (h.compare (V := V) hi ht hv)

theorem Prepared.projected (h : d.Prepared P θ) (hi : i ≤ p.m) :
    (d.packet P θ Wb).Exterior p l d.S (fun t => Causal.Exterior.coord (P t) [])
      (Young.actual p l θ) i :=
  ⟨fun t ht x hx hband j =>
    (h.old.comparison t ht _ (fun _ _ => rfl) x hx hband j).restrict hi,
    h.young.comparison⟩

variable {X : Type*} [TopologicalSpace X]

theorem preparation_uniform (hH : 1 ≤ H) (hlo : 0 < lo) (hC₀ : 1 ≤ C₀)
    (hc : p.c ≤ c₁) (hB : 2003+4*p.C ≤ p.B) (hV : 3 ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X],
    ∀ d : FrameData p H lo hi l,
      ∀ P : ℝ → PreparedOld.Input p.α C₀ l, ContinuousOn P (Icc 0 d.S) →
      ∀ a : X → Path, PreparedYoung.Source c₁ l d.T a → ∀ x, d.Prepared P (a x) := by

  filter_upwards [Old.data (zero_le_one.trans hH) hC₀ hlo hB,
    p.ready,Young.budget p hc hV,frequencies p H hi hlo]
    with l ho hd hy hf
  intro X _ d P hP a ha x
  exact ⟨ho d.S P d.lam hP d.lam_cont (hf d),
    Young.of_source ha hd.d₁ hV hy x d.time.2⟩

theorem preparation (hH : 1 ≤ H) (hlo : 0 < lo) (hC₀ : 1 ≤ C₀)
    (hc : p.c ≤ c₁) (hB : 2003+4*p.C ≤ p.B) (hV : 3 ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l,
      ∀ P : ℝ → PreparedOld.Input p.α C₀ l, ContinuousOn P (Icc 0 d.S) →
      ∀ a : X → Path, PreparedYoung.Source c₁ l d.T a → ∀ x, d.Prepared P (a x) := by
  filter_upwards [preparation_uniform (p := p) (hi := hi) hH hlo hC₀ hc hB hV] with l h
  exact h (X := X)

end FrameData

variable {X : Type*} [TopologicalSpace X] {C₀ c₁ : ℝ}

/-- For each fixed order the profile estimates hold before the
projection is known to be inactive. At a time when the old observation
is fixed by that projection, use `FrameData.Prepared.residual`. -/
theorem prepared_early_uniform (a : Parameters) (i : ℕ) (hC₀ : 1 ≤ C₀) (hc : a.c ≤ c₁)
    (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V) :
    ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X],
    ∀ d : FrameData (a.tune i) a.H a.lo a.hi l,
      ∀ P : ℝ → PreparedOld.Input a.α C₀ l, ContinuousOn P (Icc 0 d.S) →
      ∀ f : X → Path, PreparedYoung.Source c₁ l d.T f →
      ∀ (x : X) (Wb : Path) (g : Field),
        (d.packet P (f x) Wb).Slow (a.tune i) l d.S →
        Stream.Joining (a.tune i) l d.S Wb g →
        d.Prepared P (f x) ∧
        ∃ W : Path, (d.packet P (f x) Wb).Solution (a.tune i) l d.S g W ∧
          (d.packet P (f x) Wb).EarlyBounds (a.tune i) l d.S W i := by
  filter_upwards [FrameData.preparation_uniform (p := a.tune i) (hi := a.hi)
    a.strain a.positive hC₀ hc hB hV,FrameData.scale_ready (a.tune i) a.H a.hi,
    on_prefix a i] with l h hs he
  intro X _ d P hP f hf x Wb g hb hg
  have h₀ := h d P hP f hf x
  have hp := h₀.physical hb hg
  obtain ⟨W,hw⟩ := d.solution hs a.positive hp
  exact ⟨h₀,W,hw,he d _ _ _ _ _ hp hw⟩

theorem prepared_early (a : Parameters) (i : ℕ) (hC₀ : 1 ≤ C₀) (hc : a.c ≤ c₁)
    (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData (a.tune i) a.H a.lo a.hi l,
      ∀ P : ℝ → PreparedOld.Input a.α C₀ l, ContinuousOn P (Icc 0 d.S) →
      ∀ f : X → Path, PreparedYoung.Source c₁ l d.T f →
      ∀ (x : X) (Wb : Path) (g : Field),
        (d.packet P (f x) Wb).Slow (a.tune i) l d.S →
        Stream.Joining (a.tune i) l d.S Wb g →
        d.Prepared P (f x) ∧
        ∃ W : Path, (d.packet P (f x) Wb).Solution (a.tune i) l d.S g W ∧
          (d.packet P (f x) Wb).EarlyBounds (a.tune i) l d.S W i := by
  filter_upwards [prepared_early_uniform a i hC₀ hc hB hV] with l h
  exact h (X := X)

end GsqgSingular.EarlyEnergy
