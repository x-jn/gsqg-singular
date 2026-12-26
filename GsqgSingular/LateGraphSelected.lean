/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# Restriction of the selected solution to the actual clock

The extension in the linear estimate lives on [-Q²,0]. Both suprema
decrease under restriction, and the two polynomial factors are unchanged.
At a selected mode the analytic cap gives the uncapped exponential exactly.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 620000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator

def active (G : Grid) (K : ℝ) := {j : ℤ | j ≠ 0 ∧ |G.freq j| ≤ K}
def band (G : Grid) (K : ℝ) := {j : ℤ | |G.freq j| ≤ K}

theorem band_finite (G : Grid) (K : ℝ) : (band G K).Finite := by
  let R : ℤ := ⌈K * G.N⌉
  apply (Set.finite_Icc (-R) R).subset
  intro j hj
  have hp : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  have he : |G.freq j| ≤ K := hj
  rw [Grid.freq,abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  have hh : |(j:ℝ)| ≤ (R:ℝ) := he.trans (Int.le_ceil _)
  have hz : |j| ≤ R := by exact_mod_cast hh
  exact abs_le.mp hz

theorem active_finite (G : Grid) (K : ℝ) : (active G K).Finite :=
  (band_finite G K).subset fun _ hj => hj.2

namespace Moving
variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K k : ℝ} {G : Grid} (P : Moving)

abbrev Full := Icc (-(P.Q^2)) (0:ℝ)
def lift (t : P.Time) : P.Full := ⟨t, P.start.trans t.property.1,t.property.2⟩

theorem pathSup_point {X : Type*} [NormedAddCommGroup X]
    (d g : ℝ → ℝ) (J : X → ℝ) (u : C(P.Full,X)) (k : ℝ) (t : P.Full)
    (hd : Monotone d) (hd₀ : 0 < d (-(P.Q^2))) (hJ : Continuous J) :
    Real.exp (P.radius t * |k|) * g |k| * J (u t) / d t ≤
      pathSup (-(P.Q^2)) P.radius d g J k u := by
  let f : C(P.Full,ℝ) := ⟨fun s => Real.exp (P.radius s * |k|) * g |k| * J (u s),
    ((((movingRadius_continuous ..).comp continuous_subtypeVal).mul continuous_const).rexp.mul
      continuous_const).mul (hJ.comp u.continuous)⟩
  have hb : BddAbove (range fun s : P.Full => f s / d s) := by
    refine ⟨‖f‖ / d (-(P.Q^2)),?_⟩
    rintro _ ⟨s,rfl⟩
    exact div_le_div₀ (norm_nonneg _) (f.apply_le_norm s) hd₀ (hd s.property.1)
  exact le_csSup hb (mem_range_self t)

variable (O : Observation E m H) (ι : Jet E m →L[ℝ] V)

theorem energy_restrict (hι : ∀ z, √2 * ‖ι z‖ = ‖O.embed z‖)
    (hK : 0 ≤ K) (hk : |k| ≤ K) (u : C(P.Time,Jet E m)) (v : C(P.Full,Jet E m))
    (he : ∀ t, v (P.lift t) = u t) :
    (P.Z O).energy.value K k u ≤ graphEnergy ι P.radius P.v k v := by
  refine (P.Z O).energy.value_le fun t => ?_
  have hb := P.pathSup_point P.v (vFactor m) (fun z => ‖ι z‖) v k (P.lift t)
    (energyWeight_mono P.rpos.le P.growth _ _) (P.v_pos _) ι.continuous.norm
  rw [he t, vFactor,abs_abs] at hb
  rw [P.Z_energy, num,height_finite hK,min_eq_left hk,← hι]
  apply le_trans _ hb
  exact le_of_eq (by change _ = Real.exp (P.radius t * |k|) * _ * _ / P.v t; ring)

theorem jet_restrict (E : Set ℝ) [CompactSpace E] {m : ℕ} (O : Observation E m H)
    (hK : 0 ≤ K) (hk : |k| ≤ K) (u : C(P.Time,Jet E m)) (v : C(P.Full,Jet E m))
    (he : ∀ t, v (P.lift t) = u t) (j : ℕ) :
    ((P.Z O).jet j).value K k u ≤ graphJets P.radius P.w k v j := by
  refine ((P.Z O).jet j).value_le fun t => ?_
  have hb := P.pathSup_point (P.w j) (fun z => horizontal m z j)
    (fun z => ‖component E m j z‖) v k (P.lift t)
    (jetWeight_mono P.rpos.le P.growth P.ηpos _ _ _) (P.w_pos _ _) (component E m j).continuous.norm
  rw [he t, horizontal,abs_abs] at hb
  rw [P.Z_jet,num,height_finite hK,min_eq_left hk]
  exact hb

theorem mode_restrict (hι : ∀ z, √2 * ‖ι z‖ = ‖O.embed z‖)
    (hK : 0 ≤ K) (hk : |k| ≤ K) (u : C(P.Time,Jet E m)) (v : C(P.Full,Jet E m))
    (he : ∀ t, v (P.lift t) = u t) :
    (P.Z O).mode K k u ≤ graphIntegrand ι P.L P.radius P.v P.w k v := by
  have he₀ := P.energy_restrict O ι hι hK hk u v he
  exact add_le_add (mul_le_mul (discount_le P.large k) he₀
      ((P.Z O).energy.value_nonneg ..)
      ((discount_pos P.large k).le.trans (discount_le P.large k)))
    (Finset.sum_le_sum fun j _ => P.jet_restrict E O hK hk u v he j)

/-- On the actual clock, assembling the selected modes loses no
additional constant. The forcing is charged on the full grid. -/
theorem selected {C U : ℝ} (hι : ∀ z, √2 * ‖ι z‖ = ‖O.embed z‖)
    (hK : 0 ≤ K) (hL : 2 ≤ P.L) (hm : (m:ℝ)+1 ≤ P.L)
    (hS : P.S ≤ U * P.L^41) (hC : 0 ≤ C)
    (F : P.Paths G K E m) (f : ℤ → C(P.Time,Jet E m)) (v : ℤ → C(P.Full,Jet E m))
    (he : ∀ n t, v n (P.lift t) = f n t) (hz : ∀ n ∉ active G K, v n = 0)
    (hx : ∀ n ∈ active G K, LinearEstimates m P.L 1 P.S C P.D (G.freq n)
      (P.A0 O K (G.freq n) (coeff F n)) (P.sourceEarly K (G.freq n) (coeff F n))
      (graphEnergy ι P.radius P.v (G.freq n) (v n)) (P.Aj K (G.freq n) (coeff F n))
      (graphJets P.radius P.w (G.freq n) (v n))) :
    ∃ V : P.Paths G K E m, coeff V = f ∧
      (P.Z O).mass V ≤ WeightedStep.cost m C U * P.Y O F := by
  have hu : -(P.Q^2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  obtain ⟨hs,ht⟩ := WeightedStep.lattice_step (F := v) (ξ := G.freq)
    (g := fun n => P.A0 O K (G.freq n) (coeff F n))
    (b := fun n => P.sourceEarly K (G.freq n) (coeff F n))
    (A := fun n => P.Aj K (G.freq n) (coeff F n))
    (ι := ι) (ρ := P.radius) (w := P.w) (v := P.v) (P := 1)
    hu hL hm ⟨le_rfl, one_le_pow₀ P.large⟩ hS hC P.Dpos.le
    (fun _ => ⟨P.A0_nonneg .., P.early_nonneg .., fun _ _ => P.Aj_nonneg ..⟩)
    (P.Y_summable O F) hz hx
  have h (n : ℤ) : (P.Z O).mode K (G.freq n) (f n) ≤
      graphIntegrand ι P.L P.radius P.v P.w (G.freq n) (v n) := by
    by_cases hn : n ∈ active G K
    · exact P.mode_restrict O ι hι hK hn.2 _ _ (he n)
    have hs₀ : f n = 0 := by
      ext t
      rw [← he n t,hz n hn]
      rfl
    rw [hs₀,GraphNorm.mode_zero,hz n hn,WeightedStep.integrand_zero hu]
  have hr := Summable.of_nonneg_of_le (fun n => (P.Z O).mode_nonneg K (G.freq n) (f n)) h hs
  have hf : Capped.Finite G (ENNReal.ofReal K) P.W f :=
    Summable.of_nonneg_of_le (fun _ => weight_nonneg ..) (fun _ => P.weight_le_Z O ..)
      (hr.mul_left (P.jetCost m))
  refine ⟨hf.toSpace,hf.coefficient,?_⟩
  rw [GraphNorm.mass,hf.coefficient]
  exact (hr.tsum_le_tsum h hs).trans ht

end Moving
end GsqgSingular.LateGraph
