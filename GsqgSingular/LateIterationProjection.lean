/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationDiscard
public import GsqgSingular.LateIterationScale
public import GsqgSingular.LateProfileMotion
public import GsqgSingular.LateProfileCutoff

@[expose] public section

/-!
# A uniform error threshold for the moving lattice

The threshold is independent of the motion and the observation. The
physical estimate is for the computed nonlinear residual itself.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph


open StripTimes PacketBudget
open LateProfile.Primitive (Localized)
open LateProfile.Lattice (motion_price motion_base motion_period motion_cells)

variable {α ε H M : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem final_projection (I : LateGraph.Range) (ha : 1 < α) (hu : α < 2)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hH : 0 ≤ H) (hM : 0 < M)
    (E : ℝ) (b c m : ℕ) (O : Observation (domain ε) m V) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, A.f ∈ Icc I.lo I.hi →
      let P := A.clock α b c
      let G := grid H l
      let Δ := radius α 30 l
      let N := rounds (mass M l)
      ∀ (S : Scheme P G (domain ε) m (cap_nonneg M l) Δ)
        (r : InitialRow α ε m b c A H M) {gain : ℝ},
      S.residual r = r.f →
      Controlled S O r (ballPower α m) gain →
      (∀ i < N, (S.run r i).Reflects) →
      (∀ i < N, ∀ t, Localized (G.period/2) (LateProfile.Primitive.edge Δ i)
        (Capped.field (S.run r i).f t) ε) →
      ∀ t, GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
        (Real.exp (-60000 * mass M l)) (Capped.field (S.residual (S.run r N)) t) := by
  obtain ⟨k,hk,_,hcost⟩ := motion_price I E α b c m
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hρ : 0 < I.lo/16 := div_pos I.pos (by norm_num)
  obtain ⟨B,_,δ,_,hc⟩ := motion_cells I ha hu hH hM E b c m
  filter_upwards [hc,hcost,LateProfile.projection_room (A := k) hM hρ m,
    LateProfile.Window.cutoff_data ha hu hH hM.le hk' he m] with l hb hq hp hcut
  intro A hA P G Δ N S r gain hr hctrl hpar hs t
  have hh := (hb A hA).2
  have hP : 122000 ≤ P.base * mass M l :=
    hp.1.trans (mul_le_mul_of_nonneg_right (motion_base I A hA α b c).1
      (zero_le_one.trans (mass_ge hM.le l)))
  have hη := (hcut (G := G) (Δ := Δ) (N := N) rfl rfl
    (motion_period H l).le rfl).2.2
  have h₀ : P.r₀ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ A.large)
  have ha' : nextScale l ^ (-2 * ballPower α m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos A.large (by linarith only [ballPower_ge α m])
  have hq' : 1 ≤ q l ^ (k:ℝ) := Real.one_le_rpow (q_ge_one l) hk'.le
  exact S.final_error r O he he' (radius_pos ..) hr
    (fun i hi => hh (i+1) hi) hpar hs (mass_ge hM.le l) rfl hP h₀ ha'
    (zero_le_one.trans hq') (hq A hA) hq' hp.2 (fun i hi => (hctrl i hi).2.1) hη t

end GsqgSingular.LateIteration
