/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeExpansion
public import GsqgSingular.Horizontal.LatticeSynthesis
public import GsqgSingular.Horizontal.Cutoff
public import GsqgSingular.Horizontal.Scale

@[expose] public section

/-!
# Lattice graph operators and differences

The singular kernels here are the same vertical jet operators used for
the mixed measure. Each tuple is retained before taking a projection.
The constant for the cutoff error contains the integrable spatial tail.
The estimate for a change of scale is in the original space.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet GraphKernel

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {ε L R η r : ℝ}
    (G : Grid) (W : Weights T) {U : ι → Weights T}

/-- Separate time weights for each input, and a single simultaneous output. -/
def lift (σ : Symbol ι T E m) (B : ℝ) (hb : 0 ≤ B)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)
    (hs : ∀ k v t, A (W.ω t) (∑ i, G.freq (k i)) (σ k v t) ≤
      B * ∏ i, A (W.ω t) (G.freq (k i)) (v i t)) : Family G U W E m where
  symbol := σ
  cost := B
  nonneg := hb
  radius := hρ
  time := hw
  bound k v t := by
    refine (hs k v t).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => A_nonneg (W.ω_pos t).le _ _)
      (fun i _ => A_mono (W.ω_pos t).le (hω t i) _ _)) hb

/-- An operator for each positive degree, using a single path norm. -/
def diagonal (hw : ∀ t, W.w t ≤ 1)
    (σ : ∀ n : ℕ, Symbol (Fin (n+1)) T E m)
    (B a : ℝ) (hb : 0 ≤ B) (ha : 0 ≤ a)
    (hs : ∀ n k v t, A (W.ω t) (∑ i, G.freq (k i)) (σ n k v t) ≤
      B * (↑(n+1) + 1 : ℝ)^m * a^(n+1) * ∏ i, A (W.ω t) (G.freq (k i)) (v i t)) :
    Expansion G W E m B a where
  family n := lift G W (σ n) _ (by positivity) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun t => by
      rw [Fin.prod_const]
      exact pow_le_of_le_one (W.w_pos t).le (hw t) (by omega)) (hs n)
  B_nonneg := hb
  A_nonneg := ha
  bound _ := le_rfl

variable [FirstCountableTopology T] (D : KernelData ε m)

/-- All nonempty tuples are allowed. In particular this accepts a distinct
time weight for each factor of a multilinear estimate. -/
def graphFamily [DecidableEq ι] [Nonempty ι]
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) : Family G U W (domain ε) m :=
  lift G W (fun k => D.kernel W (fun i => G.freq (k i)))
    (D.cost * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι)
    (by have := D.cost_nonneg; positivity) hω hρ hw
    (fun _ => D.kernel_bound W _)

/-- The full graph potential increment, starting at degree one. -/
def graph (hw : ∀ t, W.w t ≤ 1) : Expansion G W (domain ε) m D.cost 8 :=
  diagonal G W hw (fun _ k => D.kernel W (fun i => G.freq (k i))) _ _
    D.cost_nonneg (by norm_num) fun n k v t => by
      simpa only [Fintype.card_fin] using D.kernel_bound W (fun i => G.freq (k i)) v t

/-- Horizontal localization minus the full operator. -/
def cut (hw : ∀ t, W.w t ≤ 1)
    (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1) (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1) :
    Expansion G W (domain ε) m (D.cutoffCost R) 8 :=
  diagonal G W hw (fun _ k =>
    D.kernel W (fun i => G.freq (k i)) - D.full.kernel W (fun i => G.freq (k i))) _ _
    (D.cutoffCost_nonneg hR) (by norm_num) fun n k v t => by
      simpa only [Fintype.card_fin, sub_apply] using
        D.cutoff_kernel W hR hsame hχ (fun i => G.freq (k i)) v t

variable {G W D} {K : ℝ≥0∞}

/-- The cutoff error has a small Lipschitz norm even when the output
includes the first variation and the zero frequency. -/
theorem cutoff_difference (hw : ∀ t, W.w t ≤ 1)
    (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → D.χ r = 1) (hχ : ∀ r, D.χ r ∈ Icc (0:ℝ) 1)
    (s : Set ℤ) (hr : 8*r < 1) {x y : Space G K W (domain ε) m}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    let P := (graph G W D hw).series K
    let P' := (graph G W D.full hw).series K
    ‖(project G K W s).map (domain ε) m
      ((P.sum x - P'.sum x) - (P.sum y - P'.sum y))‖ ≤
      Series.majorant (m+1) (D.cutoffCost R * 2^m * 8) 8 r * ‖x-y‖ :=
  Expansion.compare (H := cut G W D hw hR hsame hχ)
    (F := graph G W D hw) (F' := graph G W D.full hw) (fun _ _ => rfl) s hr hx hy

variable (G W D)

/-- Relative variation of the horizontal scale. The parameter η remains
outside the exponential arity factor. Both operators use the same inputs. -/
def scale (hw : ∀ t, W.w t ≤ 1) (V : Weights T)
    (hχ : LogCutoff D.χ L) (hη : 0 ≤ η)
    (hr : ∀ t, V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2)
    (hd : ∀ t, |V.ω t - W.ω t| ≤ η * W.ω t) :
    Expansion G W (domain ε) m (D.cost * (2*(5+L)*η)) 32 :=
  diagonal G W hw (fun _ k =>
    D.kernel W (fun i => G.freq (k i)) - D.kernel V (fun i => G.freq (k i))) _ _
    (by have := D.cost_nonneg; have := hχ.nonneg; positivity) (by norm_num)
    fun n k v t => by
      refine (D.scale_kernel W V hχ t (hr t) (hd t) (fun i => G.freq (k i)) v).trans_eq ?_
      rw [Fintype.card_fin, KernelData.scaleCost, KernelData.cost, Nat.add_sub_cancel, pow_succ]
      ring

end GsqgSingular.Horizontal.Capped
