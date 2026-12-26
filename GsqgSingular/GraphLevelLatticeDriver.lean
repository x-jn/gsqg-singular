/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticePhysical
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# The forced linear graph equation in a moving clock

The multiplier λ/ω converts the horizontal derivative in the weighted
coordinates into the physical factor λ. In particular the formula
also works on the space with ω identically one.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)
open WeightedStep (extend)

variable {α ε a d Q : ℝ} {φ : ℝ → ℝ} {m n : ℕ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hn : n+1 ≤ m) (u F : Space G K W (domain ε) m)

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

def ratio (W : Weights (Window a)) : C(Window a,ℂ) :=
  ⟨fun s => ↑(S.lam s / W.ω s),Complex.continuous_ofReal.comp
    ((scalePath S).continuous.div W.ω.continuous (fun s => (W.ω_pos s).ne'))⟩

def scaledSource : Space G K W (domain ε) m :=
  (clock G K W (domain ε) m (ratio S W)).map (linear w S hp u + F)

def driver : Space G K W (domain ε) n := dx hn (scaledSource w S hp u F)

theorem scaledSource_coeff (i : ℤ) (s : Window a) :
    coeff (scaledSource w S hp u F) i s = (↑(S.lam s / W.ω s) : ℂ) •
      (mode w m (S.lam s*G.freq i) (S.shear s) (coeff u i s) + coeff F i s) := by
  rw [scaledSource,clock_coeff,coeff_add,add_apply,linear_coeff]
  rfl

theorem driver_coeff (i : ℤ) (s : Window a) :
    coeff (driver w S hp hn u F) i s = (Complex.I * ↑(S.lam s*G.freq i)) •
      derivativeCLM (domain ε) m (by omega : 0+n ≤ m)
        (mode w m (S.lam s*G.freq i) (S.shear s) (coeff u i s) + coeff F i s) := by
  rw [driver,dx_coeff,scaledSource_coeff,map_smul,smul_smul]
  have he : Complex.I * ↑(W.ω s * G.freq i) * ↑(S.lam s / W.ω s) =
      Complex.I * ↑(S.lam s * G.freq i) := by
    rw [mul_assoc,← Complex.ofReal_mul,mul_comm (W.ω s),mul_assoc,
      mul_div_cancel₀ _ (W.ω_pos s).ne',mul_comm (G.freq i)]
  rw [he]

theorem evolves_driver
    (hd : ∀ (i : ℤ) (s : Window a), HasDerivWithinAt (extend (coeff u i))
      ((Complex.I * ↑(S.lam s*G.freq i)) •
        (mode w m (S.lam s*G.freq i) (S.shear s) (coeff u i s) + coeff F i s))
      (Window a) s) : Evolves u (driver w S hp hn u F) := by
  intro i s y
  let L := (coordCLM (domain ε) m 0 y).restrictScalars ℝ
  have he := L.hasFDerivAt.comp_hasDerivWithinAt _ (hd i s)
  rw [driver_coeff,map_smul,smul_apply,coord_derivativeCLM]
  have hd' : HasDerivWithinAt (L ∘ extend (coeff u i))
      (coord (domain ε) m 0 ((Complex.I * ↑(S.lam s*G.freq i)) •
        (mode w m (S.lam s*G.freq i) (S.shear s) (coeff u i s) + coeff F i s)) y)
      (Window a) s := he
  rw [map_smul,smul_apply] at hd'
  exact hd'

theorem graph_scaledSource (ha : a ≤ 0) (s : Window a) (x : ℝ) (y : domain ε) :
    graph ha (scaledSource w S hp u F) ((s,x),y) =
      (S.lam s / W.ω s) * graph ha (linear w S hp u + F) ((s,x),y) := by
  rw [← graph_smul]
  apply graph_congr
  intro i
  rw [scaledSource,clock_coeff,coeff_smul,smul_apply]
  rfl

end GsqgSingular.GraphLevel.Lattice
