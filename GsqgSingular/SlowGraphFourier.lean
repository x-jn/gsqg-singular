/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphUnique

@[expose] public section

/-!
# The physical Fourier coefficients and arbitrary real moments

Inversion is over a period in the graph coordinate x. The real exponent
can be bounded by any integer above it. Both summability and the numerical
bound are asserted explicitly.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε R a : ℝ} {C : Clock T} {G : Grid} {m p : ℕ}
    {u : C.Paths G (domain ε) m}

theorem graph_periodic (u : C.Paths G (domain ε) m) (t y : ℝ) :
    Function.Periodic (fun x => graphPath u ((t,x),y)) G.period := by
  intro x
  change (value 0 (synth G ∞ C.weights (domain ε) m (x+G.period) (C.clip t) u) y).re = _
  rw [Capped.periodic]
  rfl

def hat (G : Grid) (f : GraphLevel.Event → ℝ) (t : ℝ) (j : ℤ) (y : ℝ) :=
  (G.period : ℂ)⁻¹ * ∫ x in G.cell, phase G (-j) x * (f ((t,x),y) : ℂ)

theorem RealOdd.fourier (h : RealOdd u) (t : Time T) (j : ℤ) (y : domain ε) :
    coord (domain ε) m 0 (coeff u j t) y = hat G (graphPath u) t j y := by
  let L := coordCLM (domain ε) m 0 y
  have h₁ : Continuous (fun x : ℝ => field u x t) :=
    (continuous_field u).comp (continuous_id.prodMk continuous_const)
  have h₂ : Continuous (phase G (-j)) := by unfold phase; fun_prop
  have hi : IntegrableOn (fun x =>
      phase G (-j) x • synth G ∞ C.weights (domain ε) m x t u) G.cell :=
    (h₂.smul h₁).continuousOn.integrableOn_compact isCompact_Icc
  change L (coeff u j t) = _
  rw [inversion u t j, map_smul, ← L.integral_comp_comm hi, smul_eq_mul, hat]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [map_smul, smul_eq_mul]
  change phase _ _ _ * evaluation G C.weights m x t y u =
    phase _ _ _ * (plane u (C.clip t) (x,y) : ℂ)
  rw [clip_val, eval_represents (h.represents t) (x,y) y.property]

def realMoment (C : Clock T) (R a k : ℝ) (v : C(Time T, Jet (domain ε) m)) :=
  ⨆ t, Real.exp (R*|k|) * P (C.scale t) k ^ a * ‖v t‖

theorem realMoment_bounded (h : C.Reserve R p) (ha : a ≤ p) (k : ℝ)
    (v : C(Time T, Jet (domain ε) m)) :
    0 ≤ C.realMoment R a k v ∧ C.realMoment R a k v ≤ weight C.weights ∞ k v := by
  let : Nonempty (Time T) := ⟨C.start⟩
  have hm (t : Time T) : Real.exp (R*|k|) * P (C.scale t) k ^ a * ‖v t‖ ≤
      weight C.weights ∞ k v := by
    refine le_trans ?_ (C.moment_le h k v t)
    have hp := Real.rpow_le_rpow_of_exponent_le (one_le_P (C.pos t).le k) ha
    rw [Real.rpow_natCast] at hp
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
      (norm_nonneg _)
  have hb : BddAbove (range fun t =>
      Real.exp (R*|k|) * P (C.scale t) k ^ a * ‖v t‖) :=
    ⟨weight C.weights ∞ k v,forall_mem_range.mpr hm⟩
  exact ⟨(mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (P_nonneg (C.pos C.start).le k) a))
    (norm_nonneg _)).trans (le_ciSup hb C.start),ciSup_le hm⟩

theorem realMoment_bound (h : C.Reserve R p) (ha : a ≤ p)
    (u : C.Paths G (domain ε) m) :
    Summable (fun j => C.realMoment R a (G.freq j) (coeff u j)) ∧
    (∑' j : ℤ, ⨆ t, Real.exp (R * |G.freq j|) *
      P (C.scale t) (G.freq j) ^ a * ‖coeff u j t‖) ≤ ‖u‖ := by
  have hn (j : ℤ) := realMoment_bounded h ha (G.freq j) (coeff u j)
  have hs := Summable.of_nonneg_of_le (fun j => (hn j).1)
    (fun j => (hn j).2) (hasSum_weight u).summable
  exact ⟨hs,(hs.tsum_le_tsum (fun j => (hn j).2)
    (hasSum_weight u).summable).trans (hasSum_weight u).tsum_eq.le⟩

end GsqgSingular.SlowGraph.Clock
