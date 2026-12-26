/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphResult
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# The weighted bound for the Fourier integrals of the physical graph

The derivatives in the norm below are taken within the closed bands.
Each vertical supremum, each time supremum and the full integer sum
have explicit boundedness or summability proofs.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε R b : ℝ} {G : Grid} {m : ℕ}

def verticalNorm (ε : ℝ) (m : ℕ) (f : ℝ → ℂ) :=
  ∑ i : Fin (m+1), ⨆ y : domain ε, ‖iteratedDerivWithin i.val f (domain ε) y‖

structure RepresentsMode (v : Jet (domain ε) m) (f : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ m f (domain ε)
  coordinates : ∀ i : Fin (m+1), ∀ y : domain ε,
    coord (domain ε) m i v y = iteratedDerivWithin i.val f (domain ε) y
  bounded : ∀ i : Fin (m+1), BddAbove (range fun y : domain ε =>
    ‖iteratedDerivWithin i.val f (domain ε) y‖)
  size : verticalNorm ε m f = ‖v‖


theorem representsMode (he : 0 < ε) (he' : ε ≤ 1/10)
    {v : Jet (domain ε) m} {f : ℝ → ℂ}
    (h : ∀ y : domain ε, coord (domain ε) m 0 v y = f y) : RepresentsMode v f := by
  obtain ⟨hp,hd⟩ := domain_geometry he he'
  have h₀ : EqOn (Horizontal.Compactness.rep (coord (domain ε) m 0 v)) f (domain ε) := by
    intro y hy
    rw [Horizontal.Compactness.rep_of_mem _ hy]
    exact h ⟨y,hy⟩
  have h₁ (i : Fin (m+1)) (y : domain ε) :
      coord (domain ε) m i v y = iteratedDerivWithin i.val f (domain ε) y :=
    (coord_eq_deriv _ _ hp hd v i y).trans (iteratedDerivWithin_congr h₀ y.property)
  refine ⟨(contDiffOn_rep _ _ hp hd v).congr h₀.symm,h₁,?_,?_⟩
  · intro i
    refine ⟨‖v‖,forall_mem_range.mpr fun y => ?_⟩
    rw [← h₁]
    exact norm_coordCLM_le _ _ _ _ _
  · rw [verticalNorm,norm_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp_rw [h₁]

namespace Clock

variable {C : Clock T} {u : C.Paths G (domain ε) m}


theorem hat_integrable (u : C.Paths G (domain ε) m) (t : Time T) (j : ℤ) (y : domain ε) :
    IntegrableOn (fun x =>
      phase G (-j) x * (graphPath u ((t,x),y) : ℂ)) G.cell := by
  have hc : Continuous (fun x : ℝ => field u x t) :=
    (continuous_field u).comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (phase G (-j)) := by unfold phase; fun_prop
  have hg : Continuous (fun x : ℝ => graphPath u ((t,x),y)) :=
    (Complex.continuous_re.comp ((coordCLM (domain ε) m 0 y).continuous.comp hc)).congr
      fun x => (sample_zero C (field u) t x y).symm
  exact (hp.mul (Complex.continuous_ofReal.comp hg)).continuousOn.integrableOn_compact
    isCompact_Icc

theorem RealOdd.physical_mode (h : RealOdd u) (he : 0 < ε) (he' : ε ≤ 1/10)
    (t : Time T) (j : ℤ) :
    RepresentsMode (coeff u j t) (hat G (graphPath u) t j) :=
  representsMode he he' (h.fourier t j)

def physicalWeight (C : Clock T) (ε : ℝ) (m : ℕ) (R b k : ℝ)
    (F : Time T → ℝ → ℂ) :=
  ⨆ t : Time T, Real.exp (R * |k|) * P (C.scale t) k ^ b * verticalNorm ε m (F t)


theorem physicalWeight_eq (C : Clock T) {v : C(Time T, Jet (domain ε) m)}
    {F : Time T → ℝ → ℂ} (h : ∀ t, RepresentsMode (v t) (F t)) (R b k : ℝ) :
    C.physicalWeight ε m R b k F = C.realMoment R b k v := by
  unfold physicalWeight realMoment
  exact iSup_congr fun t => congrArg (_ * ·) (h t).size

theorem physical_bounded (C : Clock T) {v : C(Time T, Jet (domain ε) m)}
    {F : Time T → ℝ → ℂ} (h : ∀ t, RepresentsMode (v t) (F t)) (R b k : ℝ) :
    BddAbove (range fun t : Time T =>
      Real.exp (R * |k|) * P (C.scale t) k ^ b * verticalNorm ε m (F t)) := by
  have hw : Continuous (fun t => P (C.scale t) k) :=
    continuous_const.add (C.scale.continuous.mul continuous_const)
  have hx := hw.rpow_const (p := b) (fun t =>
    Or.inl (zero_lt_one.trans_le (one_le_P (C.pos t).le k)).ne')
  apply IsCompact.bddAbove
  apply isCompact_range
  exact (((continuous_const (y := Real.exp (R*|k|))).mul hx).mul v.continuous.norm).congr fun t =>
    congrArg (_ * ·) (h t).size.symm


/-- The Fourier coefficient is the integral over an entire physical cell.
The real variable in the last slot is the original vertical label. -/
structure PhysicalBound (C : Clock T) (G : Grid) (ε : ℝ) (m : ℕ)
    (R b r : ℝ) (f : GraphLevel.Event → ℝ) : Prop where
  integral : ∀ (t : Time T) (j : ℤ) (y : domain ε), IntegrableOn (fun x =>
    phase G (-j) x * (f ((t,x),y) : ℂ)) G.cell
  smooth : ∀ (t : Time T) (j : ℤ), ContDiffOn ℝ m (hat G f t j) (domain ε)
  vertical : ∀ (t : Time T) (j : ℤ) (i : Fin (m+1)), BddAbove (range fun y : domain ε =>
    ‖iteratedDerivWithin i.val (hat G f t j) (domain ε) y‖)
  temporal : ∀ j, BddAbove (range fun t : Time T =>
    Real.exp (R * |G.freq j|) * P (C.scale t) (G.freq j) ^ b *
      verticalNorm ε m (hat G f t j))
  total : ∃ N ≤ r, HasSum (fun j : ℤ => C.physicalWeight ε m R b (G.freq j)
    (fun t => hat G f t j)) N


theorem Conclusion.physical {κ : ℝ → ℝ → ℝ} {φ lam : ℝ → ℝ} {β ν : Scalar T}
    {Ψ : Time T → Field} {r : ℝ} (h : Conclusion κ φ lam ν β Ψ r R b u)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hl : ∀ t : Time T, lam t = C.scale t) :
    C.PhysicalBound G ε m R b r (graphPath u) := by
  have hv := h.parity.physical_mode he he'
  refine ⟨hat_integrable u,fun t j => (hv t j).smooth,fun t j => (hv t j).bounded,?_,?_⟩
  · intro j
    exact physical_bounded C (v := coeff u j) (F := fun t => hat G (graphPath u) t j)
      (fun t => hv t j) _ _ _
  · have hm := h.moment
    simp_rw [hl] at hm
    refine ⟨_,hm,?_⟩
    have hw (j : ℤ) := physicalWeight_eq C (v := coeff u j)
      (F := fun t => hat G (graphPath u) t j) (fun t => hv t j) R b (G.freq j)
    simp_rw [hw]
    exact h.summable.hasSum

end Clock

theorem Strip.physical_bound {H l α A B : ℝ} {hl : 1 ≤ l} {P : Profile α ε m}
    {S : Strip T H l} {X : C(Time T, PreparedOld.Input α B l)}
    {u : S.Space α ε A hl m} (h : S.conclusion P A R b X u) :
    (S.clock α A hl).PhysicalBound (PreparedOld.grid H l) ε m R b
      (sizeScale l) (Clock.graphPath u) := by
  unfold Strip.conclusion at h
  exact h.physical P.positive P.small (fun _ => rfl)

end GsqgSingular.SlowGraph
