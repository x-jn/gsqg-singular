/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphScale

@[expose] public section

/-!
# Uniform bounds for a selected response at the physical scales
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter Real
namespace GsqgSingular.LateGraph.Motion
open Horizontal VerticalJet Capped StripTimes Propagator PacketBudget
open Moving (localDx)

variable {α ε Q C M H E L K l : ℝ} {φ χ : ℝ → ℝ} {m : ℕ} {G : Grid}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)
  (D : Motion L E) (O : Observation (domain ε) m V)

def right (N X : (D.clock α b c).Paths G K (domain ε) m) :=
  (D.stretch α b c).velocity (D.full w hm hp b c) N X

abbrev Solution (N U X : (D.clock α b c).Paths G K (domain ε) m) (C : ℝ) :=
  (D.clock α b c).Inverse O N U X (D.right w hm hp b c N X) C
    (initialPrice α m L E) (tinyPrice L E) (D.speed w hm hp b c C)

def factor (B C : ℝ) := B * (C + 1)

theorem factor_nonneg {B : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) : 0 ≤ factor B C :=
  mul_nonneg hB (add_nonneg hC zero_le_one)

theorem factor_le {B : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (M l : ℝ) :
    B * (C * log ((rounds (mass M l):ℝ)+2) + 1) ≤ updateCost M (factor B C) l := by
  rw [updateCost,factor,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have ht : 0 ≤ log ((rounds (mass M l):ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (rounds (mass M l))])
  linarith only [ht,hC]

variable {w hm hp b c O} {A : Motion (nextScale l) E} {B : ℕ → ℝ} {t : ℝ} {n i : ℕ}
  {N U X : (A.clock α b c).Paths (grid H l) (cap M l) (domain ε) m}

theorem Standard.work (s : A.Standard w hm hp b c H M C B t n)
    (h : A.Solution w hm hp b c O N U X C) :
    (A.clock α b c).workMass U + (A.clock α b c).workMass (A.right w hm hp b c N X) ≤
      q l ^ n * (A.clock α b c).Y O N :=
  h.work.trans (mul_le_mul_of_nonneg_right s.pair ((A.clock α b c).Y_nonneg O N))

theorem Standard.localized (s : A.Standard w hm hp b c H M C B t n)
    (h : A.Solution w hm hp b c O N U X C) (hi : i ≤ rounds (mass M l)) :
    (∀ j, symbol ((grid H l).freq j) • coeff
      (((A.clock α b c).admissible (cap_nonneg M l)).mask (grid H l) (domain ε) m
        (etaCoeff (grid H l) (radius α 30 l) i) U) j =
      coeff (localDx (cap_nonneg M l) (radius α 30 l) i U X) j) ∧
    ((A.clock α b c).Z O).mass (localDx (cap_nonneg M l) (radius α 30 l) i U X) ≤
      updateCost M (factor (B m) C) l * (A.clock α b c).Y O N := by
  obtain ⟨h₁,h₂⟩ := h.localized (cap_nonneg M l) (s.cells m i hi)
    (Nat.cast_le.mpr hi) (s.pos m).le (radius_pos ..) (A₀ := 1)
    ((s.room).trans_eq (one_mul _).symm)
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (factor_le (s.pos m).le s.nonneg M l)
    ((A.clock α b c).Y_nonneg O N))⟩

theorem Standard.comm (s : A.Standard w hm hp b c H M C B t n)
    (h : A.Solution w hm hp b c O N U X C) (hi : i ≤ rounds (mass M l))
    (hχ : GraphKernel.Window χ) :
    (A.clock α b c).Y O
      ((A.cut w hm hp b c hχ (radius α 20 l)).act (grid H l) (cap M l)
         (localDx (cap_nonneg M l) (radius α 30 l) i U X) -
        ((A.clock α b c).admissible (cap_nonneg M l)).mask (grid H l) (domain ε) m
          (etaCoeff (grid H l) (radius α 30 l) i)
          ((A.full w hm hp b c).act (grid H l) (cap M l) X)) ≤
      q l ^ n * remote α l * (A.clock α b c).Y O N := by
  have hc := (A.stretch α b c).pk_comm w hm hp A.shearPath hχ O h s.nonneg
    (cap_nonneg M l) (radius_pos ..) s.large hi (s.cells m i hi)
    (s.cells (m+1) i hi) (s.pos m).le (s.pos (m+1)).le
  exact hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right s.cost (remote_nonneg α l)) ((A.clock α b c).Y_nonneg O N))

end GsqgSingular.LateGraph.Motion
