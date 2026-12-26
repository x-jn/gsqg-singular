/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripProduct
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# Composition estimates with arbitrary clock multipliers

The weighted difference estimates are proved at a common time. The
pointwise multiplication takes place on the full lattice before any
frequency projection, for either finite or infinite caps.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped

namespace Powers

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {a b r : ℝ}

omit [CompactSpace T] in
theorem many_congr (n : ℕ) (u v : Fin (n+1) → C(T, Jet E m)) (t : T)
    (h : ∀ i, u i t = v i t) : many n u t = many n v t := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [many,many]
    exact congrArg₂ (fun x y => prodCLM E m x y) (h 0)
      (ih (fun i => u i.succ) (fun i => v i.succ) (fun i => h i.succ))

variable (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E) (hw : ∀ t, W.w t ≤ 1)

def series (c : ℕ → Space G K W E m) :
    FormalMultilinearSeries ℂ (Space G K W E m) (Space G K W E m) :=
  fun n => multiply n hl hd hw (c n)

theorem sub (c d : ℕ → Space G K W E m) :
    series hl hd hw (c-d) = series hl hd hw c - series hl hd hw d := by
  funext n
  exact map_sub (multiply n hl hd hw) (c n) (d n)

variable {c d : ℕ → Space G K W E m} {u v : Space G K W E m}

theorem bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ n, ‖c n‖ ≤ b*a^n) :
    Series.Bound (series hl hd hw c) m ((m+1 : ℝ)*b) a := by
  refine ⟨by positivity,ha,fun n => ?_⟩
  refine (multiply_norm n hl hd hw (c n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hc n)
    (by positivity : 0 ≤ (m+1 : ℝ)*(n+1 : ℝ)^m)).trans_eq ?_
  ring

theorem many_local (n : ℕ) (b : Space G K W E m) {t : T}
    (h : (observations G K W E m).Same t u v) :
    (observations G K W E m).Same t
      (multiply n hl hd hw b (fun _ => u)) (multiply n hl hd hw b (fun _ => v)) := by
  intro j
  let F := YoungStrip.product G W m n hl hd hw
  let p : Fin (n+1) → Space G K W E m := Fin.cons b (fun _ => u)
  let q : Fin (n+1) → Space G K W E m := Fin.cons b (fun _ => v)
  have hp := (ContinuousMap.evalCLM ℂ t).hasSum (F.coefficient p j)
  have hq := (ContinuousMap.evalCLM ℂ t).hasSum (F.coefficient q j)
  refine hp.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) hq.tsum_eq)
  split
  · refine many_congr n (paths p k) (paths q k) t ?_
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [paths,p,q,Fin.cons_succ]
      exact h _
  · rfl

theorem local_series (hp : Series.Bound (series hl hd hw c) m b a) :
    (observations G K W E m).Local (series hl hd hw c) a := by
  intro t u v hu hv he j
  let p := series hl hd hw c
  let L := (observations G K W E m).eval t j
  have hs {z : Space G K W E m} (hz : a * ‖z‖ < 1) :=
    L.hasSum (p.hasSum (x := z) (by simpa [p] using hp.in_radius hz))
  exact (hs hu).tsum_eq.symm.trans
    (Eq.trans (tsum_congr fun n => many_local hl hd hw n (c n) he j) (hs hv).tsum_eq)

theorem weighted (hp : Series.Bound (series hl hd hw c) m b a)
    (σ : C(T,ℂ)) (hr : a*r < 1) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    let p := series hl hd hw c
    let M := (clock G K W E m σ).map
    ‖M (p.sum u - p.sum v)‖ ≤ Series.majorant (m+1) (b * 2^m * a) a r * ‖M (u-v)‖ :=
  (local_series hl hd hw hp).weighted_lipschitz hp (clock_scalar G K W E m σ) hr hu hv

theorem evaluated (hp : Series.Bound (series hl hd hw c) m b a)
    (hu : a*‖u‖ < 1) (x : ℝ) (t : T) (y : E) :
    HasSum (fun n => eval G K W m x t y (c n) * eval G K W m x t y u ^ n)
      (eval G K W m x t y ((series hl hd hw c).sum u)) := by
  have hs := (series hl hd hw c).hasSum (x := u) (by simpa using hp.in_radius hu)
  refine ((eval G K W m x t y).hasSum hs).congr_fun ?_
  intro n
  exact (eval_multiply n hl hd hw (c n) u x t y).symm

end Powers
end GsqgSingular.YoungStrip
