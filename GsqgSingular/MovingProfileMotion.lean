/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileSwept
public import GsqgSingular.RecoveryEnergyMotion
public import GsqgSingular.TrialInitialRows

@[expose] public section

/-!
# The measured moving profile satisfies the physical motion test

The rate is identified using the actual matched amplitude at each
index. The plateau of the trial data comes from their placement.
No equality is assumed between the trial profile and the model
profile away from this plateau.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open EarlyKernel OldField Scales FrameChain LayerScale RecoveryEnergy
open RecoveryEnergy.Geometry
open TrialUpdate (Trials)
open Causal.Observed (cutoff)

variable {α b c C c' C' m first S t : ℝ} {i n : ℕ} {Ω : ℕ → Schauder.Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path} {J : ℕ → ℝ}

theorem matched_speed (hf : 0 < first) (h : Matched n z y) (hi : i < n)
    (ht : t ∈ Icc 0 (T b)) :
    localRate α y i t (Schauder.amplitude z (i+1)) = (y i).speed α i t := by
  rw [localRate,GlobalEnergy.factor,h _ hi]
  exact LayerScale.clock (b := b) (g := lengths y) (i := i+1) (t := t) α hf
    (fun j _ => (y j).F.positive _ (right_mem_Icc.mpr (T_pos b).le))
    (fun j _ => (y j).F.positive _ ht)

theorem matched_drift (hf : 0 < first) (h : Matched n z y) (hi : i < n)
    (ht : t ∈ Icc 0 (T b)) (f : Field) (x : Point) :
    packetDrift z y i t f x = (y i).speed α i t • Kd α (cutoff α b i) f x := by
  rw [packetDrift,matched_speed hf h hi ht]
  rfl

/-- Simultaneous for every length, every trial and every physical
prefix. Thresholds are independent of the number of layers and the
constants in the growth estimates. -/
theorem motion (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c C c' C' m S : ℝ} {n : ℕ} {Ω : ℕ → Schauder.Window}
      {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path} {J : ℕ → ℝ},
      0 < first → S ∈ Icc 0 (T b) → Growth b c' C' n (lengths y) →
      Matched n z y → TrialInitial.Placed m J n z W →
      ∀ i < n, (∀ t ∈ Icc 0 (T b), ContDiff ℝ (4:ℕ) (W i t)) →
        (∀ t ∈ Icc 0 (T b), ∀ x, W i t x ∈ Icc 0 1) →
        (∀ t ∈ Icc 0 (T b), ∀ x : Point, |x.2| ≤ 3/4 → W i t x = 1) →
        Swept α b i (y i) (W i) → Motion z y i (W i) S := by
  obtain ⟨K,hK,h⟩ := inner_speed ha hu
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop (4*K),
    cutoff_small ha hu,swept_small] with b hb hK' hd hL
  intro first c C c' C' m S n Ω z y W J hf hS hg hm hp i hi hr hb' he hs
  have hh (t : ℝ) (ht : t ∈ Icc 0 (T b)) (x : Point) (hx : |x.2| ≤ 13/20) :
      ‖Kd α (cutoff α b i) (W i t) x‖ ≤ K :=
    h (hd i) (uniform_of_range ((hr t ht).of_le (by norm_num)) (hb' t ht))
      (core_of_plateau (he t ht)) hx
  have hv := fun t ht => drift_sup (v := (y i).speed α i)
    (W := W i) (t := t) (hh t ht)
  obtain ⟨h₁,h₂⟩ := hs.prefix hS (hL i) (fun t ht => (hv t ht).2)
  refine ⟨hp.flat ha hu hb i hi,fun t ht => hr _ (Icc_subset_Icc_right hS.2 ht),_,
    h₁,h₂,Eventually.of_forall ?_⟩
  intro t ht x _ hx
  have ht' := Icc_subset_Icc_right hS.2 (Ioo_subset_Icc_self ht)
  have hpos := (stage_clock (y i) i ha).1.pos t ht'
  have hrate : (y i).speed α i t ≤ 4 * H b (i+1) := by
    rw [← matched_speed hf hm hi ht']
    exact factor_bound ha hu hf hg hm hi ht'
  rw [matched_drift hf hm hi ht',norm_smul,Real.norm_eq_abs,abs_of_pos hpos,
    Prod.smul_snd,smul_eq_mul]
  refine ⟨(mul_le_mul hrate (hh t ht' x hx.le) (norm_nonneg _)
    (mul_nonneg (by norm_num) (H_pos _ _).le)).trans ?_,(hv t ht').1 _ hx.le⟩
  exact le_trans (by exact le_of_eq (by ring)) (shear_cost (by linarith only [hb]) hK' i)

end GsqgSingular.MovingProfile
end
