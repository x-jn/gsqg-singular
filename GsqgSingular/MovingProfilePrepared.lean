/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileHigh
public import GsqgSingular.EarlyEnergyPrepared

@[expose] public section

/-!
# High derivatives for the prepared fields

Only the slow estimates and the joining trace are needed at
increasing orders. The old projection and the young source remain
the same, with no higher-order assumptions on their paths.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open EarlyEnergy
open TrialInitial (High Bounded)
open StripTimes (epsilon)

variable {C₀ c₁ : ℝ}

def jetBudget (a : Parameters) (D : ℕ → ℝ) (k : ℕ) : ℝ :=
  2^k*(1+max a.D (D k))

theorem prepared_high (a : Parameters) (D V r : ℕ → ℝ)
    (hC₀ : 1 ≤ C₀) (hc : a.c ≤ c₁) (hB : 2003+4*a.C ≤ a.B)
    (hV : 3 ≤ a.V) :
    ∃ H : ℕ → ℝ, Monotone H ∧ (∀ k, r k ≤ H k) ∧
      ∀ {X : Type*} [TopologicalSpace X] {j : ℕ} {l : ℝ} (d : Datum a j l)
        (P : ℝ → PreparedOld.Input a.α C₀ l) (f : X → Path)
        (x : X) (Wb : Path) (g : Field) (W : Path),
        ContinuousOn P (Icc 0 d.S) → PreparedYoung.Source c₁ l d.T f →
        (d.packet P (f x) Wb).Solution (a.tune j) l d.S g W →
        (∀ k, H k ≤ l →
          let p := (a.adjust (D k) (V k)).tune k
          (d.packet P (f x) Wb).Slow p l d.S ∧ Stream.Joining p l d.S Wb g) →
        High l H (jetBudget a D) (W 0) := by
  have hh (k : ℕ) := FrameData.preparation_uniform (p := (a.adjust (D k) (V k)).tune k)
    (hi := a.hi) a.strain a.positive hC₀ hc hB (hV.trans (le_max_left _ _))
  obtain ⟨H₀,_,hr₀,hp⟩ := threshold hh r
  obtain ⟨H,hH,hr,h⟩ := early_high a D V H₀
  refine ⟨H,hH,fun k => (hr₀ k).trans (hr k),?_⟩
  intro X _ j l d P f x Wb g W hP hf hw hm
  refine h d Wb (Old.field (a.tune j) a.H P d.lam)
    (Young.field (a.tune j) l (f x)) g W hw ?_
  intro k hk
  have hpre := hp k l ((hr k).trans hk) (d.reindex k (D k) (V k)) P hP f hf x
  exact hpre.physical (hm k hk).1 (hm k hk).2

/-- A single fixed-order assignment suffices down to the low-order
threshold. Its admissibility above the kth threshold is deduced for
that same assignment. -/
theorem prepared_assignment (a : Parameters) (D V r : ℕ → ℝ)
    (hC₀ : 1 ≤ C₀) (hc : a.c ≤ c₁) (hB : 2003+4*a.C ≤ a.B)
    (hV : 3 ≤ a.V) :
    ∃ H : ℕ → ℝ, Monotone H ∧ (∀ k, r k ≤ H k) ∧
      ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X] (d : Datum a 8 l)
        (P : ℝ → PreparedOld.Input a.α C₀ l) (f : X → Path)
        (x : X) (Wb : Path) (g : Field),
        ContinuousOn P (Icc 0 d.S) → PreparedYoung.Source c₁ l d.T f →
        (d.packet P (f x) Wb).Slow (a.tune 8) l d.S →
        Stream.Joining (a.tune 8) l d.S Wb g →
        (∀ k, H k ≤ l →
          let p := (a.adjust (D k) (V k)).tune k
          (d.packet P (f x) Wb).Slow p l d.S ∧ Stream.Joining p l d.S Wb g) →
        d.Prepared P (f x) ∧
        ∃ W : Path, (d.packet P (f x) Wb).Solution (a.tune 8) l d.S g W ∧
          (d.packet P (f x) Wb).EarlyBounds (a.tune 8) l d.S W 8 ∧
          High l H (jetBudget a D) (W 0) ∧ Bounded 9 (W 0) (jetBudget a D) ∧
          (∀ t ∈ Icc 0 d.S, StripMollify.Slice (W t)) ∧
          (∀ t ∈ Icc 0 d.S, ContDiff ℝ (4:ℕ) (W t)) ∧
          (∀ t ∈ Icc 0 d.S, ∀ z, ‖fderiv ℝ (W t) z‖ ≤ 2*(1+a.D)) ∧
          ∀ t ∈ Icc 0 d.S, ∀ z, |W t z-Wb t z| ≤ epsilon l^2 := by
  obtain ⟨H,hH,hr,hh⟩ := prepared_high a D V r hC₀ hc hB hV
  refine ⟨H,hH,hr,?_⟩
  filter_upwards [prepared_early_uniform a 8 hC₀ hc hB hV,Stream.cb_epsilon (a.tune 8)]
    with l hp he
  intro X _ d P f x Wb g hP hf hslow hg hhigh
  obtain ⟨hready,W,hw,hb⟩ := hp d P hP f hf x Wb g hslow hg
  have hphys := hready.physical hslow hg
  obtain ⟨hs,h₄,hd⟩ := early_low d hphys hw hb
  refine ⟨hready,W,hw,hb,hh d P f x Wb g W hP hf hw hhigh,
    early_nine d hphys hb D,hs,h₄,hd,?_⟩
  intro t ht z
  exact (he _ _ _ hb.control hw.toRegular t ht 0 (by change 0+2 ≤ (11:ℕ); decide)).val z

end GsqgSingular.MovingProfile
end
