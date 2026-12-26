/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSelectedMode
public import GsqgSingular.LateGraphTerminal

@[expose] public section

/-!
# The finite selection and its uniform scale bounds

One operator is fixed for each exterior motion, independently of the
forcing. The power of Q and the constants in the logarithmic factor
are common to all motions and all tuned terminal frequencies.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set MeasureTheory Real Filter
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Propagator Hyperplane WeightedStep StripTimes PacketBudget
open Band (density Scales)

variable {E α ε R H M Q : ℝ} {m b c : ℕ} {φ : ℝ → ℝ}
  [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def tunedRange : Range where
  lo := 3/4 * Band.kc (density φ) (α-1) 0
  hi := Band.kc (density φ) (α-1) 0
  pos := mul_pos (by norm_num) (Band.kc_pos σ w.bump.profile le_rfl
    (Band.Bstar_pos σ w.bump.profile))
  upper := by linarith only [Band.kc_pos σ w.bump.profile le_rfl (Band.Bstar_pos σ w.bump.profile)]

theorem pk_inverse (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hb : 30*⌈E⌉₊+200 ≤ b) (hc : movingFloor α E m b ≤ c) (hH : 0 ≤ H) (hM : 0 < M) :
    ∃ (C : ℝ) (B : ℕ → ℝ) (t : ℝ) (n : ℕ),
      0 < C ∧ (∀ a, 0 < B a) ∧ 0 < t ∧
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
  obtain ⟨B,t,n,hB,ht,hA⟩ := Range.standard (E := E) w hm hp b c
    (tunedRange w σ) hH hM (Motion.price_nonneg φ α m C)
  refine ⟨C,B,t,n,hC,hB,ht,?_⟩
  filter_upwards [tendsto_next.eventually hS,hA] with l hl hr
  intro f hf
  obtain ⟨U,Y,hu⟩ := hl hf
  refine ⟨U,Y,?_⟩
  intro A he
  obtain ⟨F,p⟩ := hu A he
  subst f
  exact ⟨hr A ⟨hf.lower,hf.upper⟩,F,p,p.solve hm hp (cap_nonneg M l)⟩

end GsqgSingular.LateGraph
