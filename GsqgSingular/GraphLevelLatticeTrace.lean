/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeTransport
public import GsqgSingular.GraphLevelLatticeSlice

@[expose] public section

/-!
# Closing the bracket with the physical potential and the external trace

The full potential and the prescribed external field can be realized
at a different horizontal derivative scale from the equation. The
coefficient equality only has to hold at the current time.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε l ν β : ℝ} {m : ℕ} {G : Grid} {K J : ℝ≥0∞}
    {V W : Weights (Window a)} {κ : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {I : Set ℤ}
    {u H F : Space G K W (domain ε) m} {D B : Space G J V (domain ε) m}
    {Ψ : Field} {s : Window a} {ha : a ≤ 0}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000

def SourceTrace (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (B : Space G J V (domain ε) m) (s : Window a) (l ν β : ℝ) (Ψ : Field) : Prop :=
  ∀ y : domain ε, ∃ c : ℝ, ∀ x,
    -(β/2) * (y.val + graph ha u ((s,x),y))^2 +
      Ψ (x/l,y.val + graph ha u ((s,x),y)) = ν * graph ha B ((s,x),y) + c

def Balance (s : Window a) (l : ℝ) (I : Set ℤ)
    (H F : Space G K W (domain ε) m) (D B : Space G J V (domain ε) m) : Prop :=
  ∀ i, (↑(W.ω s / l) : ℂ) • coeff H i s + coeff (F - selected I F) i s =
    coeff D i s + coeff B i s

theorem Balance.physical (hb : Balance s l I H F D B) (ha : a ≤ 0) (x : ℝ) (y : domain ε) :
    W.ω s / l * graph ha H ((s,x),y) + graph ha (F - selected I F) ((s,x),y) =
      graph ha D ((s,x),y) + graph ha B ((s,x),y) := by
  rw [← graph_smul,← graph_add,← graph_add]
  apply graph_congr
  intro i
  rw [coeff_add,add_apply,coeff_smul,smul_apply,coeff_add,add_apply]
  exact hb i

theorem Bracket.of_trace (hB : SourceTrace ha u B s l ν β Ψ)
    (hb : Balance s l I H F D B)
    (hD : ∀ x (y : domain ε), graph ha D ((s,x),y) =
      graphPotential κ l p (slice (graph ha u) s) (x,y) - graphPotential κ l p 0 (x,y)) :
    Bracket ha κ p I u H F s l ν β Ψ := by
  intro y hy
  let z : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
  obtain ⟨c,hc⟩ := hB z
  let c₀ := graphPotential κ l p 0 (0,y)
  refine ⟨ν*c₀+c,?_⟩
  funext x
  have h₀ : graphPotential κ l p 0 (x,z) = c₀ := rfl
  change ν * graphPotential κ l p (slice (graph ha u) s) (x,z) -
    β/2 * (z.val + graph ha u ((s,x),z))^2 + Ψ (x/l,z.val + graph ha u ((s,x),z)) =
      ν * (W.ω s / l * graph ha H ((s,x),z) + graph ha (F - selected I F) ((s,x),z)) +
        (ν*c₀+c)
  rw [hb.physical ha x z,hD x z,h₀,sub_eq_add_neg,add_assoc,← neg_mul,hc x]
  ring

theorem same_slice {v : Space G J V (domain ε) m} (ha : a ≤ 0)
    (h : ∀ i, coeff u i s = coeff v i s) : slice (graph ha u) s = slice (graph ha v) s := by
  funext z
  exact graph_congr ha h z.1 z.2

theorem Bracket.of_series (A : KernelData ε m)
    (hq : A.q = fun y => (p y : ℂ)) (hκ : GraphKernel.Agrees κ A.α A.c A.χ)
    {v : Space G J V (domain ε) m} (hw : ∀ t, V.w t ≤ 1)
    (hv : ‖v‖ ≤ 1/32) (hr : Capped.Hermitian v)
    (he : ∀ i, coeff u i s = coeff v i s)
    (hB : SourceTrace ha u B s (V.ω s) ν β Ψ)
    (hb : Balance s (V.ω s) I H F (((Capped.graph G V A hw).series J).sum v) B) :
    Bracket ha κ p I u H F s (V.ω s) ν β Ψ := by
  apply Bracket.of_trace hB hb
  intro x y
  rw [same_slice ha he]
  exact graph_series ha A hq hκ hw hv hr s x y

theorem Bracket.of_periodic {α L δ C : ℝ}
    {P T : Space G J V (domain ε) m → Space G J V (domain ε) m}
    (h : PeriodicPair α L δ p C P T)
    {v : Space G J V (domain ε) m} (hv : ‖v‖ ≤ 1/32) (hr : Capped.Hermitian v)
    (he : ∀ i, coeff u i s = coeff v i s)
    (hB : SourceTrace ha u B s (V.ω s) ν β Ψ)
    (hb : Balance s (V.ω s) I H F (T v) B) :
    Bracket ha (onPeriod L (periodicKernel α δ)) p I u H F s (V.ω s) ν β Ψ := by
  apply Bracket.of_trace hB hb
  intro x y
  rw [same_slice ha he]
  exact periodic_series ha h hv hr s x y

end GsqgSingular.GraphLevel.Lattice
