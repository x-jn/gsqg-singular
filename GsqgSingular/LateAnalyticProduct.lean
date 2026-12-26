/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticClock
public import GsqgSingular.LateAnalyticParity
public import GsqgSingular.LateAnalyticTransfer
public import GsqgSingular.LateAnalyticHeight

@[expose] public section

/-!
# Full lattice quadratic shear including the zero mode
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

open scoped ComplexConjugate
namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration LateGraph
open LateGraph.Moving.Stretch LateLipschitz

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {G : Grid} {J : ℝ≥0∞} {K ε α : ℝ} {φ : ℝ → ℝ} {m : ℕ}

theorem parity_scalar {δ : ℂ} {u : Space G J W (domain ε) m}
    (hu : Parity δ u) {a : ℂ} (ha : conj a = a) : Parity δ (a • u) := by
  constructor
  · intro j t y
    simp only [coeff_smul,smul_apply,value_smul,Pi.smul_apply,
      smul_eq_mul,map_mul,ha,hu.1]
  · intro j t y
    simp only [coeff_smul,smul_apply,value_smul,Pi.smul_apply,
      smul_eq_mul,hu.2]
    ring

theorem parity_clock {δ : ℂ} {u : Space G J W (domain ε) m}
    (hu : Parity δ u) (c : C(T,ℂ)) (hc : ∀ t, conj (c t) = c t) :
    Parity δ ((clock G J W (domain ε) m c).map u) := by
  constructor
  · intro j t y
    simp only [clock_coeff,value_smul,Pi.smul_apply,smul_eq_mul,map_mul,hc,hu.1]
  · intro j t y
    simp only [clock_coeff,value_smul,Pi.smul_apply,smul_eq_mul,hu.2]
    ring

variable (w : Propagator.StripProfile α ε φ)

def pairAt {X : Type*} (u v : X) : Fin 2 → X := Fin.cons u (fun _ => v)

def pairFamily (G : Grid) (m : ℕ) (hw : ∀ t, W.w t ≤ 1) :=
  YoungStrip.product G W m 1 (domain_geometry w.width w.thin).1
    (domain_geometry w.width w.thin).2 hw

theorem pair_value (hw : ∀ t, W.w t ≤ 1) (k : Fin 2 → ℤ)
    (u v : Space G J W (domain ε) m) (t : T) (y : domain ε) :
    value 0 ((pairFamily w G m hw).symbol k
      (paths (G := G) (K := J) (U := fun _ : Fin 2 => W) (E := domain ε) (m := m)
        (pairAt u v) k) t) y =
      value 0 (coeff u (k 0) t) y * value 0 (coeff v (k 1) t) y :=
  value_product (coeff u (k 0) t) (coeff v (k 1) t) y


variable {P : Moving} {u v : P.Paths G K (domain ε) m}

theorem parity_pair (hr : P.r₀ ≤ 1) (hu : Parity (-1) u) (hv : Parity (-1) v) :
    Parity 1 (pair w hr u v) := by
  refine parity_family (pairFamily w G m (allowance_one hr))
    (pairAt u v) ?_
  intro k t y
  dsimp only
  constructor
  · rw [pair_value,pair_value,Pi.neg_apply,Pi.neg_apply,hu.1,hv.1,map_mul]
  · have h := pair_value w (allowance_one hr) (-k) u v t ⟨-y.val,band_neg y.property⟩
    refine h.trans ?_
    change value 0 (coeff u (-(k 0)) t) (-y.val) * value 0 (coeff v (-(k 1)) t) (-y.val) = _
    rw [hu.2,hv.2,pair_value]
    ring

theorem parity_bilinear (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    (hu : Parity (-1) u) (hv : Parity (-1) v) :
    Parity 1 (bilinear w hr B u v) :=
  parity_clock (parity_pair w hr hu hv) (negative B) (by intro t; simp [negative])

theorem pad_pair (I : Set ℝ) [CompactSpace I]
    (hr : P.r₀ ≤ 1) (u v : P.Paths G K (domain ε) m) :
    pad I (pair w hr u v) =
      (pairFamily w G m (W := LateIteration.uniform I) (fun _ => le_rfl)).operator 0
        (pairAt (pad I u) (pad I v)) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [pad_coeff,ContinuousMap.comp_apply]
  refine transfer (F := pairFamily w G m (allowance_one hr))
    (u := pairAt u v) (clamp I P t) t (fun k => ?_) j
  change prodCLM _ m (coeff u (k 0) (clamp I P t)) (coeff v (k 1) (clamp I P t)) =
    prodCLM _ m (coeff (pad I u) (k 0) t) (coeff (pad I v) (k 1) t)
  rw [pad_coeff,pad_coeff]
  rfl


variable {Z : Type*} [TopologicalSpace Z] {P' : Z → Moving} {I : Set ℝ} [CompactSpace I]
    {f g : ∀ z, (P' z).Paths G K (domain ε) m}

theorem tracked_pair (hr : ∀ z, (P' z).r₀ ≤ 1) (hf : Tracked I f) (hg : Tracked I g) :
    Tracked I (fun z => pair w (hr z) (f z) (g z)) := by
  unfold Tracked at *
  simp_rw [pad_pair]
  have hc : Continuous fun z => pairAt (pad I (f z)) (pad I (g z)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact hf
    | succ i => exact hg
  exact ((pairFamily w G m (W := LateIteration.uniform I) (fun _ => le_rfl)).operator 0).cont.comp hc

theorem tracked_bilinear (hr : ∀ z, (P' z).r₀ ≤ 1)
    {B : ∀ z, C((P' z).Time,ℝ)} (hB : RealTracked I B)
    (hf : Tracked I f) (hg : Tracked I g) :
    Tracked I (fun z => bilinear w (hr z) (B z) (f z) (g z)) := by
  refine tracked_clock (tracked_pair w hr hf hg) (c := fun z => negative (B z)) ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold RealTracked at hB
  exact (Complex.continuous_ofReal.comp
    ((hB.comp continuous_fst).eval continuous_snd)).neg

end GsqgSingular.LateAnalytic
