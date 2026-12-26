/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeLinear
public import GsqgSingular.GraphLevelLatticeClock
public import GsqgSingular.HyperplaneBand

@[expose] public section

/-!
# The moving linear potential on capped paths

The norm uses any positive continuous spatial scale. Its frequency
can differ from the physical frequency selected by the schedule.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)

variable {α ε a d Q : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

def shearPath : C(Window a, ℝ) :=
  ⟨fun s => S.shear s, continuousOn_iff_continuous_domRestrict.mp S.cont_shear⟩

def scalePath : C(Window a, ℝ) :=
  ⟨fun s => S.lam s, continuousOn_iff_continuous_domRestrict.mp S.cont_lam⟩

def symbol (m : ℕ) (k : ℝ) :
    C(Window a,Jet (domain ε) m) →ₗ[ℂ] C(Window a,Jet (domain ε) m) where
  toFun f := ⟨fun s => mode w m (S.lam s * k) (S.shear s) (f s),
    ((mode_continuous w m).comp (((scalePath S).continuous.mul continuous_const).prodMk
      (shearPath S).continuous)).clm_apply f.continuous⟩
  map_add' f g := ContinuousMap.ext fun s =>
    map_add (mode w m (S.lam s*k) (S.shear s)) (f s) (g s)
  map_smul' c f := ContinuousMap.ext fun s =>
    map_smul (mode w m (S.lam s*k) (S.shear s)) c (f s)

theorem symbol_bound (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (k : ℝ) (f : C(Window a,Jet (domain ε) m)) :
    weight W K k (symbol w S m k f) ≤ modeCost w m Q ‖shearPath S‖ * weight W K k f := by
  let V := atFreq W K k
  have hc := modeCost_nonneg w (hp.profile (Nat.zero_le m)).nonneg (norm_nonneg (shearPath S)) m
  refine V.envelope_le _ _ (mul_nonneg hc (weight_nonneg _ _ _ _)) fun s => ?_
  have hs : S.shear s ≤ ‖shearPath S‖ :=
    (le_abs_self _).trans (show |S.shear s| ≤ ‖shearPath S‖ from (shearPath S).norm_coe_le_norm s)
  have h₁ := mode_bound w hp (W.ω_pos s).le k (S.lam s*k) (S.shear_nonneg s s.property) (f s)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (modeCost_mono w hs Q m)
    (A_nonneg (W.ω_pos _).le _ _))
  refine (mul_le_mul_of_nonneg_left h₂ (V.factor_pos k s).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (V.le_envelope k f s) hc

def operator (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) :
    Transform G K K W W (domain ε) m m where
  symbol i := symbol w S m (G.freq i)
  cost := modeCost w m Q ‖shearPath S‖
  nonneg := modeCost_nonneg w (hp.profile (Nat.zero_le m)).nonneg (norm_nonneg _) m
  bound i f := symbol_bound w S hp (G.freq i) f

def linear (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) :
    Space G K W (domain ε) m →L[ℂ] Space G K W (domain ε) m :=
  (operator w S hp).map

theorem linear_coeff (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (u : Space G K W (domain ε) m) (i : ℤ) (s : Window a) :
    coeff (linear w S hp u) i s =
      mode w m (S.lam s*G.freq i) (S.shear s) (coeff u i s) := by
  rw [linear,Transform.coefficient]
  rfl

theorem linear_norm (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (u : Space G K W (domain ε) m) :
    ‖linear w S hp u‖ ≤ modeCost w m Q ‖shearPath S‖ * ‖u‖ :=
  (operator w S hp).bound_apply u

theorem linear_frozen_norm (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (u : Space G K W (domain ε) m) (s : Window a) :
    let T := Schedule.frozen a 0 (S.lam s) (S.shear s)
      (S.lam_nonneg _ s.property) (S.shear_nonneg _ s.property)
    ‖linear w T hp u‖ ≤ modeCost w m Q (S.shear s) * ‖u‖ := by
  intro T
  refine (linear_norm w T hp u).trans (mul_le_mul_of_nonneg_right
    (modeCost_mono w ?_ Q m) (norm_nonneg _))
  exact (ContinuousMap.norm_le _ (S.shear_nonneg _ s.property)).mpr
    (fun _ => (Real.norm_of_nonneg (S.shear_nonneg _ s.property)).le)

end GsqgSingular.GraphLevel.Lattice
