/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentYoungBounds
public import GsqgSingular.BareGlueBounds
public import GsqgSingular.OldFlowTail

@[expose] public section

/-!
# The genuine younger field for the glued material derivative

On the entire off-plateau comparison box the prepared smooth field is
exactly the physical square velocity of the younger tail, rescaled by
the moving frame. The smooth extension has global order-six bounds.
-/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent

open Scales FrameChain
open TrialUpdate (Trials)
open TrialYoung (Trapped younger movingData)
open BareGlue (frameRadius separatedYoung young normal_square cutoff_lt NearFrame)

variable {α b first B c C S t K : ℝ} {W : ℕ → Schauder.Window}
    {n i : ℕ} {p : Stage b} {z : Trials W α b first c C}
    {ha : 1 < α} {hu : α < 2}

theorem trapped_near (h : Trapped ha hu.le B n z p i t)
    (hq : Q b (i+1) ≤ Causal.Observed.cutoff α b i) (hr : TrialYoung.radius b (i+1) ≤ 1) :
    NearFrame (p.F.δ (w b i) t) (p.F.e t) (frameRadius α b i)
      (younger ha hu.le B n z (i+1) t) := by
  intro x hx hn
  have hD := hq.trans (cutoff_lt ha b i).le
  have hs := h x hx hn
  change ‖p.F.B (w b i) t x‖ ≤ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hs.1.trans hD) (hs.2.trans (hr.trans ((one_le_Q _ _).trans hD)))

theorem young_identity (h : Trapped ha hu.le B n z p i t) (ht : t ∈ Icc 0 (T b))
    (hR : 2*p.F.δ (w b i) t*frameRadius α b i < 1)
    (hd : 1 ≤ Causal.Observed.cutoff α b i)
    (hi : Integrable (movingData ha hu.le B n i z p t))
    (hn : PreparedYoung.narrow (movingData ha hu.le B n i z p t))
    (x : Point) (hx : ‖x‖ ≤ 3 * frameRadius α b i) (hy : 1/2 ≤ |x.2|) :
    young p.F α (Causal.Observed.cutoff α b i) (w b i) t (younger ha hu.le B n z (i+1) t) x =
      prepared ha hu B n z p i t x := by
  have hd' := zero_lt_one.trans_le hd
  have hf : ContDiff ℝ 1 (younger ha hu.le B n z (i+1) t) :=
    (TrialYoung.younger_smooth ha hu.le B n z (i+1) ht).of_le (by simp)
  rw [young,normal_square p.F ha hu hd' (w_pos b i) ht hf,Pi.smul_apply,
    prepared,(PreparedYoung.velocity_exact ha hd hi hn hy).2]
  exact (kd_restricted ha hu ht hR h hd' (cutoff_lt ha b i).le hx).symm

set_option maxHeartbeats 600000 in
theorem eventually_separatedYoung (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ {first : ℝ}, 0 < first →
      ∀ {W : ℕ → Schauder.Window} (B : ℝ) (n i : ℕ)
        (p : Trials W α b first c C → Stage b), Family p →
      ∀ τ : ℝ, (∀ z, (p z).admissible c C τ i) →
      ∀ (z : Trials W α b first c C) {S K : ℝ}, S ≤ T b → 3 ≤ K →
        (∀ t ∈ Icc 0 S, 2*(p z).F.δ (w b i) t*frameRadius α b i < 1) →
        (∀ t ∈ Icc 0 S, Trapped ha hu.le B n z (p z) i t) →
        separatedYoung α b i S (p z).F (younger ha hu.le B n z (i+1))
          (prepared ha hu B n z (p z) i) K := by
  filter_upwards [young_bound ha hu hc hC] with b hb
  intro first hf W B n i p hp τ had z S K hS hK hR htrap t ht
  have ht' := Icc_subset_Icc_right hS ht
  obtain ⟨hi,hn,hq,hr,hY,hjet⟩ := hb hf B n i p hp τ had z t ht'
  have hd := (one_le_Q _ _).trans hq
  refine ⟨trapped_near (hu := hu) (htrap t ht) hq hr,
    young_identity (hu := hu) (htrap t ht) ht' (hR t ht) hd hi hn, hY.of_le (by simp),?_⟩
  intro j u hu' x _
  apply (hjet j u hu' x).trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_Q _ _) (by norm_num; exact hK)

end GsqgSingular.BareTangent
