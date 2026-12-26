/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungRescale
public import GsqgSingular.LateIterationTracked

@[expose] public section

/-!
# A varying slow clock on the common time interval

We use a unit of analytic radius on the old grid to pass from separate
continuity of the coefficient paths to continuity in the polynomial
norm. The old and new time maps may both vary with the trial.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open LateIteration (Tracked pad pad_coeff clamp)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [LocallyCompactSpace Y] [Nonempty Y]
    {I : Set ℝ} [CompactSpace I] {G : Grid} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {K R M : ℝ} {J : ℝ≥0∞}
    {Q : X → Moving} {U : X → Weights Y}
    {u : ∀ z, Space G J (U z) E m} {v : ∀ z, (Q z).Paths G K E m}

def expanded (I : Set ℝ) : Weights I where
  ω := 1
  ρ := 1
  w := 1
  ω_pos _ := zero_lt_one
  ρ_nonneg _ := zero_le_one
  w_pos _ := zero_lt_one

theorem expanded_gap (I : Set ℝ) : Gap (expanded I) (LateIteration.uniform I) 1 :=
  ⟨zero_le_one,fun _ => le_rfl,fun _ => by
    change (0:ℝ)+1 ≤ 1
    rw [zero_add],fun _ => le_rfl⟩


theorem tracked {τ : ∀ z, C((Q z).Time,Y)} (hR : 1+m ≤ R)
    (hu : ∀ z, Rows R M (u z)) (hv : ∀ z, Reclock (τ z) (u z) (v z))
    (hc : ∀ j, Continuous fun z => Horizontal.Capped.coeff (u z) j)
    (hτ : Continuous fun z => (τ z).comp (clamp I (Q z))) :
    Tracked I v := by
  let f z := (τ z).comp (clamp I (Q z))
  have hr : Reserve (expanded I) m R 1 :=
    ⟨zero_lt_one,fun _ => ⟨le_rfl,le_rfl,hR⟩⟩
  choose w hw using fun z => (hu z).produce hr (f z) ∞
  have hb (z : X) : ‖w z‖ ≤ M := by
    simpa only [inv_one,one_mul] using (hw z).norm_le (hu z) hr
  have he (z : X) : pad I (v z) = (expanded_gap I).narrow (w z) := by
    refine Capped.ext fun j => ?_
    rw [pad_coeff,hv z j,Gap.narrow_coeff,hw z j]
    rfl
  have ha (j : ℤ) : Continuous fun z => Horizontal.Capped.coeff (w z) j := by
    simp_rw [fun z => hw z j]
    exact ContinuousMap.continuous_comp'.comp (hτ.prodMk (hc j))
  unfold Tracked
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (expanded_gap I).strong (K:=fun _ : X => ∞) (l:=𝓝 z) (u:=w)
    zero_lt_one tendsto_const_nhds (Eventually.of_forall hb) (hb z)
    (fun j => (ha j).tendsto z)


omit [CompactSpace Y] [LocallyCompactSpace Y] [Nonempty Y] [CompactSpace I] in
theorem time_tracking {J : Set ℝ}
    (ι : ∀ z : X, C((Q z).Time,J)) (hι : ∀ z s, (ι z s:ℝ) = (s:ℝ))
    (ha : Continuous fun z => (Q z).a) (σ : X → C(J,Y))
    (hσ : Continuous (Function.uncurry (fun z t => σ z t))) :
    Continuous fun z => ((σ z).comp (ι z)).comp (clamp I (Q z)) := by
  have hb : Continuous (fun w : X × I => ι w.1 (clamp I (Q w.1) w.2)) := by
    rw [continuous_induced_rng]
    change Continuous (fun w : X × I => (ι w.1 (clamp I (Q w.1) w.2):ℝ))
    simp only [hι]
    change Continuous fun w : X × I => max (Q w.1).a (min 0 w.2.val)
    exact (ha.comp continuous_fst).max
      (continuous_const.min (continuous_subtypeVal.comp continuous_snd))
  exact ContinuousMap.continuous_of_continuous_uncurry _ (hσ.comp (continuous_fst.prodMk hb))

end GsqgSingular.PreparedYoung
