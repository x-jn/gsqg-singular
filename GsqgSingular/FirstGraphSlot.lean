/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphAtoms
public import GsqgSingular.FirstGraphFree
public import GsqgSingular.Horizontal.LatticeStrong
public import GsqgSingular.Horizontal.LatticeEquiv

@[expose] public section

/-!
# The actual differentiated coefficient on the full lattice

A test against a single lattice atom determines every coefficient.
Thus the operator obtained from weighted convolution is the same
operator as the one in the graph equation, including the zero mode.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {ε : ℝ} {M n : ℕ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    {w : p.Layer G ε M} {v : p.Layer G ε (2*M+1)}
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (h : p.higher w v)
    (z : p.Layer G ε M) (i : Fin (n+2))

def insert (w z : p.Layer G ε M) (i : Fin (n+2)) :=
  Function.update (fun _ => w) i z

def term (w z : p.Layer G ε M) (i : Fin (n+2)) :=
  R.plane.p (n+2) (p.insert w z i)

def stack (hε : 0 < ε) (hε' : ε ≤ 1/10) (h : p.higher w v)
    (z : p.Layer G ε M) (i : Fin (n+2)) :
    Capped.Strong G ∞ (fun _ : Fin (n+2) => p.W) p.W ε M where
  i := i
  x l := (Capped.firstIso G p.W (domain ε) M).symm (p.insert w z i l)
  v _ j t := extra (p.raw v j t)
  inclusion l hl j t := by
    change l ≠ i at hl
    rw [Capped.firstIso_symm_coeff,insert,Function.update_of_ne hl]
    exact p.extra_inclusion hε hε' h _ _
  scale _ _ := le_rfl
  radius _ _ := le_rfl
  time _ := by simp only [p.time_eq, Finset.prod_const_one, le_refl]

theorem stack_coeff (l : Fin (n+2)) (j : ℤ) :
    Capped.coeff ((p.stack hε hε' h z i).x l) j = p.raw (p.insert w z i l) j :=
  Capped.firstIso_symm_coeff _ _

theorem stack_at (j : ℤ) :
    Capped.coeff ((p.stack hε hε' h z i).x i) j = p.raw z j := by
  rw [p.stack_coeff,insert,Function.update_self]

theorem stack_output (j : ℤ) :
    Capped.coeff ((p.stack hε hε' h z i).output D.toKernelData) j =
      p.raw (p.term R w z i) j := by
  let X := p.stack hε hε' h z i
  obtain ⟨hi,ht⟩ := R.plane.nonlinear.coefficient n (p.insert w z i)
  have ha := atom_sum (G := G) hi ht j
  refine ((X.family D.toKernelData).coefficient X.x j).unique (ha.congr_fun ?_)
  intro k
  by_cases hj : (∑ l, k l) = j
  · simp only [ite_eq_left hj,ite_eq_left hj.symm]
    have he : Capped.paths X.x k = fun l => p.raw (p.insert w z i l) (k l) :=
      funext fun l => p.stack_coeff hε hε' h z i l (k l)
    rw [he]
    rfl
  · simp only [ite_eq_right hj,ite_eq_right (Ne.symm hj)]

theorem factor_top (k : ℝ) (t : p.J) :
    (Capped.atFreq p.W ∞ k).factor k t = p.W.factor k t := by
  rw [Capped.factor_eq,Capped.height_top]
  rfl

def tagged (i : Fin (n+2)) (x y : ℤ → ℝ) (l : Fin (n+2)) (j : ℤ) :=
  if l = i then x j else y j

theorem tagged_summable {x y : ℤ → ℝ} (hx : Summable x) (hy : Summable y)
    (l : Fin (n+2)) : Summable (tagged i x y l) := by
  by_cases hl : l = i
  · rwa [show tagged i x y l = x by ext j; simp only [tagged,hl,↓reduceIte]]
  · rwa [show tagged i x y l = y by ext j; simp only [tagged,ite_eq_right hl]]

theorem tagged_nonneg {x y : ℤ → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (l : Fin (n+2)) (j : ℤ) : 0 ≤ tagged i x y l j := by
  unfold tagged
  split
  · exact hx j
  · exact hy j

theorem stack_controls {x : ℤ → ℝ} {f : ℤ → p.J → ℝ}
    (hx : Summable x) (h₀ : ∀ j, 0 ≤ x j)
    (hb : ∀ j t, p.W.factor (G.freq j) t * f j t ≤ x j) :
    (p.stack hε hε' h z i).Controls f (tagged i x (p.highPrice v)) where
  summable := tagged_summable i hx (p.highPrice_sum v).summable
  nonneg := tagged_nonneg i h₀ (p.highPrice_nonneg v)
  bound l j t := by
    rw [p.factor_top]
    change _ * (if l = i then f j t else
      GraphKernel.high (p.W.ω t) (G.freq j) (extra (p.raw v j t))) ≤ _
    unfold tagged
    split
    · exact hb _ _
    · exact p.highPrice_bound _ _ _

end GsqgSingular.FirstGraph.Scale
