/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMasks
public import GsqgSingular.LateGraphClock

@[expose] public section

/-!
# Finite primitive and differentiated carrier on the packet lattice
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

open Set Real Filter
open scoped Topology ENNReal

namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Admissible CutBound eta etaCoeff dxCoeff)
open YoungStrip (eval)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {W : Weights Y} {K ρ B c : ℝ} {G : Grid} {E : Set ℝ} [CompactSpace E]
    {m : ℕ}

abbrev Paths (G : Grid) (K : ℝ) (W : Weights Y) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  Space G (ENNReal.ofReal K) W E m

variable (a : Admissible W K ρ) (Δ : ℝ)

abbrev win (u : Paths G K W E m) :=
  a.mask G E m (etaCoeff G Δ 0) u

abbrev dx (u : Paths G K W E m) :=
  a.mask G E m (dxCoeff G (etaCoeff G Δ 0)) u

def layer (j : ℕ) (u : Paths G K W E m) : Paths G K W E m := (win a Δ)^[j] u

def differentiated (j : ℕ) (z p : Paths G K W E m) : Paths G K W E m :=
  layer a Δ j z + (j:ℂ) • dx a Δ (layer a Δ (j-1) p)

def series (p : ℕ) (Z : ℕ → Paths G K W E m) : Paths G K W E m :=
  ∑ j ∈ Finset.Icc 2 p, layer a Δ j (Z j)

def primitive (p : ℕ) (v : Paths G K W E m) (P : ℕ → Paths G K W E m) :
    Paths G K W E m := win a Δ v + series a Δ p P

def derivativePart (p : ℕ) (P : ℕ → Paths G K W E m) : Paths G K W E m :=
  ∑ j ∈ Finset.Icc 2 p, (j:ℂ) • dx a Δ (layer a Δ (j-1) (P j))

def initial (p : ℕ) (u v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    Paths G K W E m :=
  win a Δ u + dx a Δ v + series a Δ p Z + derivativePart a Δ p P

def predicted (p : ℕ) (v : Paths G K W E m) (B : ℕ → Paths G K W E m) :
    Paths G K W E m := win a Δ v + series a Δ p B


def remainder (p : ℕ) (v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    Paths G K W E m :=
  dx a Δ v + series a Δ p Z + derivativePart a Δ p P

theorem decompose (p : ℕ) (u v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    initial a Δ p u v Z P = win a Δ u + remainder a Δ p v Z P := by
  simp only [initial,remainder,add_assoc]

theorem series_differentiated (p : ℕ) (Z P : ℕ → Paths G K W E m) :
    series a Δ p Z + derivativePart a Δ p P =
      ∑ j ∈ Finset.Icc 2 p, differentiated a Δ j (Z j) (P j) := by
  simp only [differentiated,Finset.sum_add_distrib,series,derivativePart]

theorem initial_eq (p : ℕ) (u v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    initial a Δ p u v Z P =
      (win a Δ u + dx a Δ v) + ∑ j ∈ Finset.Icc 2 p, differentiated a Δ j (Z j) (P j) := by
  rw [initial,add_assoc,series_differentiated]

@[simp] theorem layer_zero (u : Paths G K W E m) : layer a Δ 0 u = u := rfl

theorem layer_succ (j : ℕ) (u : Paths G K W E m) :
    layer a Δ (j+1) u = win a Δ (layer a Δ j u) :=
  Function.iterate_succ_apply' (win a Δ) j u


variable {Δ}

theorem commute (hb : CutBound G Δ 0 m K ρ B c) (v : Paths G K W E m) :
    win a Δ (dx a Δ v) = dx a Δ (win a Δ v) := by
  apply cell_ext
  intro t x _
  unfold win dx
  rw [a.eta_mask hb,a.derivative_mask hb,a.derivative_mask hb,a.eta_mask hb,smul_comm]

theorem advance (hb : CutBound G Δ 0 m K ρ B c) (j : ℕ) (u v : Paths G K W E m) :
    win a Δ (differentiated a Δ j u v) + dx a Δ (layer a Δ j v) =
      differentiated a Δ (j+1) u v := by
  rw [differentiated,differentiated,Nat.add_sub_cancel,layer_succ]
  change (a.mask G E m (etaCoeff G Δ 0) (_ + _)) + _ = _
  rw [map_add,map_smul,add_assoc,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  cases j with
  | zero => simp only [Nat.cast_zero,zero_smul]
  | succ j =>
    rw [Nat.add_sub_cancel]
    have he := commute a hb (layer a Δ j v)
    rw [← layer_succ] at he
    unfold win at he ⊢
    rw [he]

theorem eval_win (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    (u : Paths G K W E m) :
    eval G (ENNReal.ofReal K) W m x t y (win a Δ u) =
      (eta G Δ 0 x:ℂ) * eval G (ENNReal.ofReal K) W m x t y u := by
  simp only [eval,ContinuousLinearMap.comp_apply,win,a.eta_mask hb,map_smul,smul_eq_mul]


theorem eval_dx (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    (u : Paths G K W E m) :
    eval G (ENNReal.ofReal K) W m x t y (dx a Δ u) =
      ((deriv (eta G Δ 0) x:ℝ):ℂ) * eval G (ENNReal.ofReal K) W m x t y u := by
  simp only [eval,ContinuousLinearMap.comp_apply,dx,a.derivative_mask hb,map_smul,smul_eq_mul]

theorem eval_layer (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    (j : ℕ) (u : Paths G K W E m) :
    eval G (ENNReal.ofReal K) W m x t y (layer a Δ j u) =
      (eta G Δ 0 x:ℂ)^j * eval G (ENNReal.ofReal K) W m x t y u := by
  induction j with
  | zero => rw [layer_zero,pow_zero,one_mul]
  | succ j ih => rw [layer_succ,eval_win a hb,ih,pow_succ',mul_assoc]

theorem eval_series (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    (p : ℕ) (Z : ℕ → Paths G K W E m) :
    eval G (ENNReal.ofReal K) W m x t y (series a Δ p Z) =
      ∑ j ∈ Finset.Icc 2 p, (eta G Δ 0 x:ℂ)^j *
        eval G (ENNReal.ofReal K) W m x t y (Z j) := by
  simp only [series,map_sum,eval_layer a hb]


theorem eval_initial (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    (p : ℕ) (u v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    let L := eval G (ENNReal.ofReal K) W m x t y
    let z := (eta G Δ 0 x:ℂ)
    let d := ((deriv (eta G Δ 0) x:ℝ):ℂ)
    L (initial a Δ p u v Z P) =
      z * L u + d * L v + ∑ j ∈ Finset.Icc 2 p,
        (z^j * L (Z j) + (j:ℂ) * (d * (z^(j-1) * L (P j)))) := by
  dsimp only
  simp only [initial_eq,map_add,map_sum,differentiated,map_smul,
    eval_win a hb,eval_dx a hb,eval_layer a hb,smul_eq_mul]

theorem center (hb : CutBound G Δ 0 m K ρ B c) (hΔ : 0 < Δ)
    {x : ℝ} (hx : |x| ≤ Δ/8) (t : Y) (y : E)
    (p : ℕ) (u v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    let L := eval G (ENNReal.ofReal K) W m x t y
    L (initial a Δ p u v Z P) = L u + ∑ j ∈ Finset.Icc 2 p, L (Z j) := by
  dsimp only
  rw [eval_initial a hb]
  have he := local_eta hΔ hb.fits hx
  simp only [he.eq_of_nhds,he.deriv_eq,deriv_const,Complex.ofReal_one,
    Complex.ofReal_zero,one_pow,one_mul,zero_mul,mul_zero,add_zero]


theorem derivative_eta (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) :
    HasDerivAt (fun w => (eta G Δ 0 w:ℂ)) ((deriv (eta G Δ 0) x:ℝ):ℂ) x := by
  let C := etaCoeff G Δ 0
  have hd := LateGraph.summable_of_cost hK hρ hb.dx.1
  have e (w : ℝ) := (hb.synthesis hK hρ w).tsum_eq
  have e' := (hb.deriv_synthesis hK hρ x).tsum_eq
  rw [← e']
  simp_rw [← e]
  exact hasDerivAt_tsum hd (LateGraph.phase_deriv G C)
    (fun j y => by rw [norm_mul,phase_norm,one_mul]) (y₀ := 0)
    (hb.synthesis hK hρ 0).summable x

theorem derivative_layer (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    (j : ℕ) {u v : Paths G K W E m}
    (hu : HasDerivAt (fun w => eval G (ENNReal.ofReal K) W m w t y v)
      (eval G (ENNReal.ofReal K) W m x t y u) x) :
    HasDerivAt (fun w => eval G (ENNReal.ofReal K) W m w t y (layer a Δ j v))
      (eval G (ENNReal.ofReal K) W m x t y (differentiated a Δ j u v)) x := by
  simp only [differentiated,map_add,map_smul,eval_dx a hb,eval_layer a hb,smul_eq_mul]
  refine (((derivative_eta a.cap a.radius hb x).pow j).mul hu).congr_deriv ?_
  rw [Pi.pow_apply]
  ring


theorem derivative_primitive (hb : CutBound G Δ 0 m K ρ B c) (x : ℝ) (t : Y) (y : E)
    {p : ℕ} {u v : Paths G K W E m} {Z P : ℕ → Paths G K W E m}
    (hu : HasDerivAt (fun w => eval G (ENNReal.ofReal K) W m w t y v)
      (eval G (ENNReal.ofReal K) W m x t y u) x)
    (hp : ∀ j ∈ Finset.Icc 2 p, HasDerivAt (fun w => eval G (ENNReal.ofReal K) W m w t y (P j))
      (eval G (ENNReal.ofReal K) W m x t y (Z j)) x) :
    HasDerivAt (fun w => eval G (ENNReal.ofReal K) W m w t y (primitive a Δ p v P))
      (eval G (ENNReal.ofReal K) W m x t y (initial a Δ p u v Z P)) x := by
  simp only [primitive,initial_eq,series,map_add,map_sum]
  apply HasDerivAt.fun_add
  · have hh := derivative_layer a hb x t y 1 hu
    simpa only [layer_succ,Nat.sub_self,layer_zero,differentiated,Nat.cast_one,one_smul,map_add] using hh
  exact HasDerivAt.fun_sum (fun j hj => derivative_layer a hb x t y j (hp j hj))

theorem norm_win (hb : CutBound G Δ 0 m K ρ B c) (u : Paths G K W E m) :
    ‖win a Δ u‖ ≤ B * log 2 * ‖u‖ := by
  have he := (a.mask_bounds hb E).1
  rw [Nat.cast_zero,zero_add] at he
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem norm_dx (hb : CutBound G Δ 0 m K ρ B c) (u : Paths G K W E m) :
    ‖dx a Δ u‖ ≤ B/Δ * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (a.mask_bounds hb E).2.1 (norm_nonneg _))


theorem norm_layer (hb : CutBound G Δ 0 m K ρ B c) (hB : 0 ≤ B)
    (j : ℕ) (u : Paths G K W E m) : ‖layer a Δ j u‖ ≤ (B * log 2)^j * ‖u‖ := by
  induction j with
  | zero => rw [layer_zero,pow_zero,one_mul]
  | succ j ih =>
    rw [layer_succ,pow_succ',mul_assoc]
    exact (norm_win a hb _).trans (mul_le_mul_of_nonneg_left ih
      (mul_nonneg hB (log_nonneg (by norm_num))))

theorem norm_series (hb : CutBound G Δ 0 m K ρ B c) (hB : 0 ≤ B)
    (p : ℕ) (Z : ℕ → Paths G K W E m) :
    ‖series a Δ p Z‖ ≤ ∑ j ∈ Finset.Icc 2 p, (B * log 2)^j * ‖Z j‖ := by
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_layer a hb hB j (Z j))

theorem norm_derivativePart (hb : CutBound G Δ 0 m K ρ B c) (hB : 0 ≤ B)
    (hΔ : 0 < Δ) (p : ℕ) (P : ℕ → Paths G K W E m) :
    ‖derivativePart a Δ p P‖ ≤ ∑ j ∈ Finset.Icc 2 p,
        (j:ℝ) * (B/Δ * ((B * log 2)^(j-1) * ‖P j‖)) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_dx a hb _).trans
    (mul_le_mul_of_nonneg_left (norm_layer a hb hB _ _) (by positivity))) (Nat.cast_nonneg _)


theorem norm_initial (hb : CutBound G Δ 0 m K ρ B c) (hB : 0 ≤ B)
    (hΔ : 0 < Δ) (p : ℕ) (u v : Paths G K W E m) (Z P : ℕ → Paths G K W E m) :
    ‖initial a Δ p u v Z P‖ ≤
      B * log 2 * ‖u‖ + B/Δ * ‖v‖ +
        (∑ j ∈ Finset.Icc 2 p, (B * log 2)^j * ‖Z j‖) +
        ∑ j ∈ Finset.Icc 2 p, (j:ℝ) * (B/Δ * ((B * log 2)^(j-1) * ‖P j‖)) := by
  unfold initial
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_derivativePart a hb hB hΔ p P))
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_series a hb hB p Z))
  exact (norm_add_le _ _).trans (add_le_add (norm_win a hb u) (norm_dx a hb v))

end GsqgSingular.PreparedYoung.Packet
