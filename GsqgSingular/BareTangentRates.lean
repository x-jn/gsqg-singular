/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentEquation

@[expose] public section

/-!
# Continuity of the time derivative up to the two end faces

The conclusion holds after any number of differentiations in space.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.BareTangent
open TorusFlow

variable {T : ℝ} {U : Velocity} {K : Parameters} {f : Field} {F G : Path}

def timeRate (T : ℝ) (F : Path) : Path :=
  fun t x => derivWithin (fun s => F s x) (Icc 0 T) t

theorem timeRate_family (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f) (n : ℕ) :
    Family (fun s : Icc 0 T => timeRate T (profile K u f n) s) := by
  have hF := profile_family hK u hu hf n
  have hG : Family (fun s : Icc 0 T =>
      fun x => fderiv ℝ (profile K u f n s) x (U s x)) :=
    (hF.deriv.prod hu).post (g := fun p : CoVec × Point => p.1 p.2)
      (contDiff_fst.clm_apply contDiff_snd)
  have hR := family_sum (F := fun (s : Icc 0 T) i => row K (terms K u f) i s)
    (I := Finset.range n) (fun i _ => row_family hK
      (fun j _ => (terms_family hK u hu hf j).1) (fun j _ => (terms_family hK u hu hf j).2))
  convert (hR.prod hG).post (g := fun p : ℝ × ℝ => p.1-p.2)
    (contDiff_fst.sub contDiff_snd) using 1
  funext q x
  rw [timeRate, (profile_rate hK u hu hf n q x).derivWithin
    (uniqueDiffOn_Icc u.positive _ q.property), Function.comp_apply, Finset.sum_apply]

theorem timeRate_jet (hF : Family (fun s : Icc 0 T => F s))
    (hG : Family (fun s : Icc 0 T => G s))
    (hd : ∀ q : Icc 0 T, ∀ x, HasDerivWithinAt (fun s => F s x) (G q x) (Icc 0 T) q)
    (q : Icc 0 T) (k : ℕ) (x : Point) (v : Fin k → Point) :
    HasDerivWithinAt (fun s => iteratedFDeriv ℝ k (F s) x v)
      (iteratedFDeriv ℝ k (G q) x v) (Icc 0 T) q := by
  let g : ℝ → ℝ := fun s => iteratedFDeriv ℝ k (G s) x v
  have hc : ContinuousOn g (Icc 0 T) :=
    (continuous_eval_const v).comp_continuousOn (time_jet_continuous hG k x)
  have h₁ := (primitive_rate q.property hc).add_const (iteratedFDeriv ℝ k (F 0) x v)
  refine h₁.congr_of_mem (fun t ht => ?_) q.property
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hp : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (ht.1.trans ht.2)
  refine sub_eq_iff_eq_add.mp (time_increment ht.1 (family_restrict hG hs)
    (hF.slice ⟨0,hp⟩) (hF.slice ⟨t,ht⟩) (fun y => (time_continuous hF y).mono hs) ?_ x v)
  intro y s hrs
  exact (hd ⟨s,hs (Ioo_subset_Icc_self hrs)⟩ y).hasDerivAt
    (Icc_mem_nhds hrs.1 (hrs.2.trans_le ht.2))

theorem profile_rate_jet (hK : K.Valid T) (u : Regular T U)
    (hu : Family (fun s : Icc 0 T => U s)) (hf : SmoothPeriodic f)
    (n : ℕ) (q : Icc 0 T) (k : ℕ) (x : Point) (v : Fin k → Point) :
    HasDerivWithinAt (fun s => iteratedFDeriv ℝ k (profile K u f n s) x v)
      (iteratedFDeriv ℝ k (timeRate T (profile K u f n) q) x v) (Icc 0 T) q := by
  refine timeRate_jet (profile_family hK u hu hf n) (timeRate_family hK u hu hf n)
    (fun p y => ?_) q k x v
  have hp := profile_rate hK u hu hf n p y
  rw [timeRate,hp.derivWithin (uniqueDiffOn_Icc u.positive _ p.property)]
  exact hp

end GsqgSingular.BareTangent
