/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphFinite
public import GsqgSingular.LateGraphUniformCut

@[expose] public section

/-!
# Selection constants independent of the packet budget

The grid, cap and number of rounds may be chosen after the order-one
selection estimate and all cutoff constants. The comparison power of
Q and the large-scale threshold may depend on the later choices.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set MeasureTheory Real Filter
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Propagator Hyperplane WeightedStep StripTimes PacketBudget
open Band (density Scales)

variable {E α ε R Q : ℝ} {m b c : ℕ} {φ : ℝ → ℝ}
  [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem pk_inverse_with_cut (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hb : 30*⌈E⌉₊+200 ≤ b) (hc : movingFloor α E m b ≤ c)
    {B : ℕ → ℝ} {t : ℝ} (hB : ∀ j, 0 < B j) (ht : 0 < t)
    (hcut : ∀ {H M : ℝ}, 0 ≤ H → 0 < M →
      ∀ᶠ l : ℝ in atTop, ∀ a i : ℕ, i ≤ rounds (mass M l) →
        CutBound (grid H l) (PacketBudget.radius α 30 l) i a (cap M l)
          ((tunedRange w σ).hi/16) (B a) t) :
    ∃ C > 0, ∀ {H M : ℝ}, 0 ≤ H → 0 < M → ∃ n : ℕ,
      ∀ᶠ l : ℝ in atTop, ∀ {f : ℝ},
        Tuned (density φ) (α-1) R (scaleMu (nextScale l)) f →
        ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
          ∀ A : Motion (nextScale l) E, A.f = f →
          A.Standard w hm hp b c H M (Motion.price φ α m C) B t n ∧
          ∃ F, A.Solver w σ m b c C U Y F ∧
            ∀ N : (A.clock α b c).Paths (grid H l) (cap M l) (domain ε) m,
              ∃ V X : (A.clock α b c).Paths (grid H l) (cap M l) (domain ε) m,
                A.Solution w hm hp b c (observation w σ m) N V X (Motion.price φ α m C) ∧
                Horizontal.Capped.coeff X = projected (grid H l) (cap M l) F
                  (Horizontal.Capped.coeff N) := by
  obtain ⟨C,hC,hS⟩ := Motion.solver_eventually w σ m b c E hb hc
  refine ⟨C,hC,?_⟩
  intro H M hH hM
  obtain ⟨n,hA⟩ := (tunedRange w σ).standard_with_cut (E := E) w hm hp b c
    hM (Motion.price_nonneg φ α m C) hB ht (hcut hH hM)
  refine ⟨n,?_⟩
  filter_upwards [tendsto_next.eventually hS,hA] with l hl hr
  intro f hf
  obtain ⟨U,Y,hu⟩ := hl hf
  refine ⟨U,Y,?_⟩
  intro A he
  obtain ⟨F,p⟩ := hu A he
  subst f
  exact ⟨hr A ⟨hf.lower,hf.upper⟩,F,p,p.solve hm hp (cap_nonneg M l)⟩

theorem pk_inverse_uniform (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hb : 30*⌈E⌉₊+200 ≤ b) (hc : movingFloor α E m b ≤ c) :
    ∃ (B : ℕ → ℝ) (t : ℝ), (∀ a, 0 < B a) ∧ 0 < t ∧
      ∃ C > 0, ∀ {H M : ℝ}, 0 ≤ H → 0 < M → ∃ n : ℕ,
      ∀ᶠ l : ℝ in atTop, ∀ {f : ℝ},
        Tuned (density φ) (α-1) R (scaleMu (nextScale l)) f →
        ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
          ∀ A : Motion (nextScale l) E, A.f = f →
          A.Standard w hm hp b c H M (Motion.price φ α m C) B t n ∧
          ∃ F, A.Solver w σ m b c C U Y F ∧
            ∀ N : (A.clock α b c).Paths (grid H l) (cap M l) (domain ε) m,
              ∃ V X : (A.clock α b c).Paths (grid H l) (cap M l) (domain ε) m,
                A.Solution w hm hp b c (observation w σ m) N V X (Motion.price φ α m C) ∧
                Horizontal.Capped.coeff X = projected (grid H l) (cap M l) F
                  (Horizontal.Capped.coeff N) := by
  obtain ⟨B,t,hB,ht,hcut⟩ := pk_cut_uniform
  let I := tunedRange w σ
  have hρ : 0 < I.hi/16 := div_pos (I.pos.trans_le I.upper) (by norm_num)
  refine ⟨B,t,hB,ht,pk_inverse_with_cut w σ hm hp hb hc hB ht ?_⟩
  intro H M hH hM
  exact hcut w.lower w.upper hH hM.le hρ

end GsqgSingular.LateGraph
