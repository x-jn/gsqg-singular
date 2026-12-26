/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialField

@[expose] public section

/-!
# The actual trial field as continuous input to the preparation

Projection is pointwise in time. Whenever the trial is geometrically
realized, all jets agree on the closed square. The common constant is
enlarged to be at least one before taking this projection.
-/

noncomputable section
open Set Real
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open SmoothStability FiniteHistory LayerScale GsqgSingular.Scales FrameChain MovingFrame
open TrialUpdate (Trials)
open TrialYoung Causal.Exterior

variable {α D C d R : ℝ}

theorem enlarge {f : Point → Point} (hD : 0 < D) (hd : 0 < d) (hC : 0 < C)
    (ha : Admissible α D C d R f) : Admissible α D (max 1 C) d R f := by
  refine ⟨ha.smooth,?_,ha.odd,ha.div⟩
  intro w z hz
  refine (ha.bound w z hz).trans ?_
  unfold Causal.Exterior.fieldBounds
  gcongr
  exact le_max_right _ _

theorem trial_class (ha : 1 < α) (hu : α < 2) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {b first c C d D R : ℝ}, 0 < first → 0 < c → 0 < D → 0 < d → d ≤ R →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
    let F := fun v : Trials W α b first c C × Causal.Time (T b) =>
      outer ha hu B n i d v.1 (y v.1) v.2
    ∃ P : C(Trials W α b first c C × Causal.Time (T b), Class α D C₀ d R),
      (∀ v, Admissible α D C₀ d R (coord (P v) [])) ∧
      (∀ v u, sqError R (coord (P v) []) (coord (P u) []) ≤ sqError R (F v) (F u)) ∧
      (∀ v, OldField.Realized α D d R (F v) →
        ∀ w, EqOn (coord (P v) w) (within R w (F v)) (box R)) := by
  obtain ⟨C₀,hC₀,had⟩ := OldField.admissible ha hu
  refine ⟨max 1 C₀,le_max_left _ _,?_⟩
  intro b first c C d D R hf hc hD hd hdr W B n i y hy F
  have hr := hd.trans_le hdr
  obtain ⟨P,hP,_,hlip,_,_,hfix⟩ :=
    project_exterior α hD hd hr (by positivity : 0 ≤ max 1 C₀) F
      (outer_continuous ha hu B n i hf hc hd R hy)
  refine ⟨P,hP,hlip,fun v hreal w => (within_eq hr (P v) w).symm.trans (hfix v ?_ w)⟩
  obtain ⟨δ,ν,ρ,H,e,M,S,g,r,a,l,u,f,hg,hδ,he,hf',hν,ho,hbox,hs,ht',hm,hv⟩ := hreal
  rw [hv]
  exact enlarge hD hd hC₀ (had hg hD hd hdr hδ he hf' hν ho hbox hs ht' hm)

end GsqgSingular.PreparedOld
