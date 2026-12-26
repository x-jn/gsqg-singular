/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# Evaluation of graph families across changes of time and weight
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {ι : Type*} [Fintype ι] {T T' : Type*}
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace T'] [CompactSpace T']
    {E : Set ℝ} [CompactSpace E] {G : Grid} {m : ℕ}
    {U : ι → Weights T} {W : Weights T}
    {U' : ι → Weights T'} {W' : Weights T'} {J J' : ℝ≥0∞}

/-- We can compare two different clocks without identifying the underlying spaces. -/
theorem transfer {F : Family G U W E m} {H : Family G U' W' E m}
    {u : ∀ i, Space G J (U i) E m} {v : ∀ i, Space G J' (U' i) E m}
    (t : T) (s : T') (h : ∀ k, F.symbol k (paths u k) t = H.symbol k (paths v k) s)
    (j : ℤ) :
    coeff (F.operator J u) j t = coeff (H.operator J' v) j s := by
  have hu := (ContinuousMap.evalCLM ℂ t).hasSum (F.coefficient u j)
  have hv := (ContinuousMap.evalCLM ℂ s).hasSum (H.coefficient v j)
  refine hu.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) hv.tsum_eq)
  split
  · exact h k
  · rfl

variable {ε : ℝ} (D : KernelData ε m)

theorem result_congr [Nonempty ι] [DecidableEq ι] {ω ν : ℝ} {hω : 0 ≤ ω} {hν : 0 ≤ ν}
    (k : ι → ℝ) {u v : ι → Jet (domain ε) m} (h : ω = ν) (he : ∀ i, u i = v i) :
    D.result hω k u = D.result hν k v := by
  subst ν
  rw [funext he]

variable [FirstCountableTopology T] [FirstCountableTopology T']

omit [CompactSpace T] [CompactSpace T'] in
theorem kernel_transfer [Nonempty ι] [DecidableEq ι]
    {u : ι → C(T,Jet (domain ε) m)} {v : ι → C(T',Jet (domain ε) m)}
    (k : ι → ℝ) (t : T) (s : T') (h : W.ω t = W'.ω s) (he : ∀ i, u i t = v i s) :
    D.kernel W k u t = D.kernel W' k v s :=
  result_congr D k (u := fun i => u i t) (v := fun i => v i s) h he

theorem family_transfer (hw : ∀ t, W.w t ≤ 1) (hw' : ∀ s, W'.w s ≤ 1)
    (n : ℕ) {u : Fin (n+1) → Space G J W (domain ε) m}
    {v : Fin (n+1) → Space G J' W' (domain ε) m}
    (t : T) (s : T') (h : W.ω t = W'.ω s)
    (he : ∀ i j, coeff (u i) j t = coeff (v i) j s) (j : ℤ) :
    coeff (((graph G W D hw).family n).operator J u) j t =
      coeff (((graph G W' D hw').family n).operator J' v) j s := by
  refine transfer t s (fun k => ?_) j
  exact kernel_transfer D (u := paths u k) (v := paths v k)
    (fun i => G.freq (k i)) t s h (fun i => he i (k i))

theorem nonlinear_transfer (hw : ∀ t, W.w t ≤ 1) (hw' : ∀ s, W'.w s ≤ 1)
    {u : Space G J W (domain ε) m} {v : Space G J' W' (domain ε) m}
    (hu : 8 * ‖u‖ < 1) (hv : 8 * ‖v‖ < 1)
    (t : T) (s : T') (h : W.ω t = W'.ω s)
    (he : ∀ j, coeff u j t = coeff v j s) (j : ℤ) :
    coeff (((graph G W D hw).nonlinear J).sum u) j t =
      coeff (((graph G W' D hw').nonlinear J').sum v) j s := by
  let F := graph G W D hw
  let H := graph G W' D hw'
  have pu := ((observations G J W (domain ε) m).eval t j).hasSum
    ((F.nonlinear J).hasSum (x := u) (by simpa using (F.nonlinear_bounds J).in_radius hu))
  have pv := ((observations G J' W' (domain ε) m).eval s j).hasSum
    ((H.nonlinear J').hasSum (x := v) (by simpa using (H.nonlinear_bounds J').in_radius hv))
  refine pu.tsum_eq.symm.trans (Eq.trans (tsum_congr fun n => ?_) pv.tsum_eq)
  match n with
  | 0 => simp [Expansion.nonlinear]
  | 1 => simp [Expansion.nonlinear]
  | n+2 =>
    exact family_transfer D hw hw' (n+1) (u := fun _ => u)
      (v := fun _ => v) t s h (fun _ => he) j


variable {P : Moving} (S : Stretch P) {K : ℝ}

theorem Qterm_transfer (hw : ∀ t, W.w t ≤ 1)
    (n : ℕ) {u : Fin (n+2) → P.Paths G K (domain ε) m}
    {v : Fin (n+2) → Space G J W (domain ε) m}
    (t : P.Time) (s : T) (h : S.lam t = W.ω s)
    (he : ∀ i j, coeff (u i) j t = coeff (v i) j s) (j : ℤ) :
    coeff (S.Qterm D n u) j t =
      coeff (((graph G W D hw).family (n+1)).operator J v) j s := by
  rw [Qterm,coeff_ofPlain]
  refine family_transfer D S.plain_le hw _ t s h ?_ j
  intro i j
  rw [coeff_toPlain]
  exact he i j

theorem Q_transfer (hw : ∀ t, W.w t ≤ 1)
    {u : P.Paths G K (domain ε) m} {v : Space G J W (domain ε) m}
    (hu : 8 * ‖S.toPlain u‖ < 1) (hv : 8 * ‖v‖ < 1)
    (t : P.Time) (s : T) (h : S.lam t = W.ω s)
    (he : ∀ j, coeff u j t = coeff v j s) (j : ℤ) :
    coeff (S.Q D u) j t =
      coeff (((graph G W D hw).nonlinear J).sum v) j s := by
  rw [S.coeff_Q]
  refine nonlinear_transfer D S.plain_le hw hu hv t s h ?_ j
  intro i
  rw [coeff_toPlain]
  exact he i

end GsqgSingular.LateGraph.Moving.Stretch
