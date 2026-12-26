/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticBalance
public import GsqgSingular.LateAnalyticHeight
public import GsqgSingular.GraphLevelLatticePhysical
public import GsqgSingular.Horizontal.LatticeReal

@[expose] public section

/-!
# Physical shear in the potential increment
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph LateLipschitz
open GraphLevel

variable {P : Moving} {G : Grid} {K α ε : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    {f v : P.Paths G K (domain ε) m}

abbrev sample (u : P.Paths G K (domain ε) m) (s : P.Time) (x : ℝ) (y : domain ε) :=
  Lattice.graph P.interval u ((s,x),y)

theorem sample_eval (u : P.Paths G K (domain ε) m) (s : P.Time) (x : ℝ) (y : domain ε) :
    sample u s x y = (YoungStrip.eval G (ENNReal.ofReal K) P.W m x s y u).re := by
  rw [sample,Lattice.graph_eq,Lattice.value_at]
  rfl

theorem eval_sample (hf : Capped.Hermitian f) (s : P.Time) (x : ℝ) (y : domain ε) :
    YoungStrip.eval G (ENNReal.ofReal K) P.W m x s y f = (sample f s x y:ℂ) := by
  rw [sample,Lattice.graph_eq]
  have h := hf.represents s (x,y.val) y.property
  change value 0 (synth G (ENNReal.ofReal K) P.W (domain ε) m x s f) y = _ at h
  rw [h,Complex.ofReal_re]
  rw [Lattice.value_at] at h
  exact h

variable (w : Propagator.StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))


theorem sample_shear (u : P.Paths G K (domain ε) m) (s : P.Time) (x : ℝ) (y : domain ε) :
    sample ((Moving.vertical (Moving.shear w m B)).act G K u) s x y =
      B s * y.val * sample u s x y := by
  have h₁ := Lattice.sum_value ((Moving.vertical (Moving.shear w m B)).act G K u) s x y
  have h₂ := (Lattice.sum_value u s x y).mul_left (↑(B s * y.val) : ℂ)
  have he := h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun i => by
    rw [shear_value,mul_left_comm]) h₂.tsum_eq)
  rw [sample,sample,Lattice.graph_eq,Lattice.graph_eq,he,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem sample_bilinear (hf : Capped.Hermitian f) (hv : Capped.Hermitian v)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    sample (bilinear w hr B f v) s x y =
      -(B s) * (sample f s x y * sample v s x y) := by
  rw [sample_eval,bilinear_eval,eval_sample hf,eval_sample hv,
    ← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem sample_half (u : P.Paths G K (domain ε) m)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    sample ((1/2:ℂ) • u) s x y = 1/2 * sample u s x y := by
  simpa using Lattice.graph_smul P.interval u (1/2) s x y

theorem sample_neg (u : P.Paths G K (domain ε) m)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    sample (-u) s x y = -sample u s x y := by
  simpa using Lattice.graph_smul P.interval u (-1) s x y


theorem sample_add (u z : P.Paths G K (domain ε) m)
    (s : P.Time) (x : ℝ) (y : domain ε) :
    sample (u+z) s x y = sample u s x y + sample z s x y :=
  Lattice.graph_add P.interval u z s x y

theorem sample_increment
    (E₀ E₁ : P.Paths G K (domain ε) m → P.Paths G K (domain ε) m)
    (hf : Capped.Hermitian f) (hv : Capped.Hermitian v) (s : P.Time) (x : ℝ) (y : domain ε) :
    sample (increment w hr B E₀ E₁ f v) s x y =
      -(B s / 2) * ((y.val + sample (f+v) s x y)^2 - (y.val + sample f s x y)^2) +
      sample (E₀ (f+v) - E₀ f) s x y + sample (E₁ (f+v)) s x y := by
  rw [increment,sample_add,sample_add,sample_add,sample_add,sample_neg,sample_shear,
    sample_bilinear w hr B hf hv,sample_half,sample_bilinear w hr B hv hv,sample_add]
  ring

end GsqgSingular.LateAnalytic
