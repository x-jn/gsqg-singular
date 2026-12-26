/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileLattice

@[expose] public section

/-!
# Spatial bounds at an arbitrary moving-lattice time

Freezing a *single* time avoids an identification of the packet clock
with the later physical clock. The fixed-time evaluation preserves
each Fourier coefficient and contracts the entire sum.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.LateProfile.Lattice
open GraphLevel GraphLevel.Estimates Horizontal Horizontal.Capped
open GraphLevel.ErrorMode.Time

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ} {R d e : ℝ}
    {K : ℝ≥0∞}

def fixed (W : Weights T) (t : T) : Weights (J 0) where
  ω := ContinuousMap.const _ (W.ω t)
  ρ := ContinuousMap.const _ (W.ρ t)
  w := ContinuousMap.const _ (W.w t)
  ω_pos _ := W.ω_pos t
  ρ_nonneg _ := W.ρ_nonneg t
  w_pos _ := W.w_pos t

def base : J 0 := ⟨0,le_rfl,le_rfl⟩

theorem fixed_weight (t : T) (k : ℝ) (u : C(T, VerticalJet.Jet E m)) :
    weight (fixed W t) K k (ContinuousMap.const _ (u t)) ≤ weight W K k u := by
  refine Weights.envelope_le _ _ _ (weight_nonneg _ _ _ _) fun _ => ?_
  exact (atFreq W K k).le_envelope k u t

theorem fixed_finite (t : T) (u : Space G K W E m) :
    Capped.Finite G K (fixed W t) (fun j => ContinuousMap.const _ (coeff u j t)) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg _ _ _ _)
    (fun _ => fixed_weight _ _ _) (hasSum_weight u).summable

def freeze (t : T) (u : Space G K W E m) := (fixed_finite t u).toSpace

theorem freeze_norm (t : T) (u : Space G K W E m) : ‖freeze t u‖ ≤ ‖u‖ := by
  rw [freeze,Capped.Finite.norm]
  exact hasSum_le (fun j => fixed_weight t _ (coeff u j))
    (Summable.hasSum (fixed_finite t u)) (hasSum_weight u)

theorem freeze_synth (t : T) (u : Space G K W E m) (x : ℝ) :
    synth G K (fixed W t) E m x base (freeze t u) = synth G K W E m x t u := by
  have hs := synth_hasSum (freeze t u) x base
  have h : wave (freeze t u) x base = wave u x t := by
    funext j
    rw [wave,freeze,Capped.Finite.coefficient]
    rfl
  rw [h] at hs
  exact hs.unique (synth_hasSum u x t)

theorem freeze_low (t : T) (u : Space G (ENNReal.ofReal R) W E m) :
    low R (freeze t u) = freeze t (low R u) := by
  refine Capped.ext fun j => ?_
  rw [low,project_coeff,freeze,freeze,Capped.Finite.coefficient,Capped.Finite.coefficient,
    low,project_coeff]
  by_cases hj : |G.freq j| ≤ R
  · simp only [indicator_of_mem (show j ∈ {i | |G.freq i| ≤ R} from hj)]
  · simp only [indicator_of_notMem (show j ∉ {i | |G.freq i| ≤ R} from hj)]
    rfl

variable {u : Space G K W (VerticalJet.domain e) m} {t : T} {f g : Field}

theorem Realizes.freeze (h : Realizes u t f) : Realizes (Lattice.freeze t u) base f := by
  intro z hz
  rw [freeze_synth]
  exact h z hz

theorem fixed_bound (he : 0 < e) (he' : e ≤ 1/10)
    (hw : W.ω t = 1) (hu : Realizes u t f) :
    Bounded (domain e) m (2^m * W.w t * ‖u‖) f :=
  (hu.freeze.bound he he' hw).enlarge (mul_le_mul_of_nonneg_left
    (freeze_norm t u) (mul_nonneg (by positivity) (W.w_pos t).le))

theorem fixed_discard (he : 0 < e) (he' : e ≤ 1/10)
    (hw : W.ω t = 1) (hR : 0 ≤ R) (hd : 0 ≤ d) (hρ : d ≤ W.ρ t)
    {U : Space G (ENNReal.ofReal R) W (VerticalJet.domain e) m}
    (hu : Realizes U t f) (hv : Realizes (low R U) t g) :
    Bounded (domain e) m (2^m * W.w t * Real.exp (-(d*R)) * ‖U‖) (f-g) := by
  have hl : Realizes (low R (freeze t U)) base g := by
    rw [freeze_low]
    exact hv.freeze
  exact (discarded he he' hw hR hd (fun _ => hρ) hu.freeze hl).enlarge
    (mul_le_mul_of_nonneg_left (freeze_norm t U)
      (mul_nonneg (mul_nonneg (by positivity) (W.w_pos t).le) (Real.exp_pos _).le))

/-- Exponential decay after the final discarded terms are multiplied
by their physical cutoffs. The statement works on any compact clock. -/
theorem projected_total {M ρ A B : ℝ} {N : ℕ}
    {η : ℕ → ℝ → ℝ} {F L : ℕ → Field}
    {U : ℕ → Space G (ENNReal.ofReal (M^2)) W (VerticalJet.domain e) m}
    (he : 0 < e) (he' : e ≤ 1/10) (hw : W.ω t = 1)
    (hM : 1 ≤ M) (hN : N = PacketBudget.rounds M)
    (hρ : 122000 ≤ ρ*M) (hρ' : ρ/2 ≤ W.ρ t)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hcost : 2^m*B*A ≤ Real.exp (500*M))
    (hU : ∀ i ≤ N, 2^m * W.w t * ‖U i‖ ≤ A * (1/2:ℝ)^i)
    (hF : ∀ i ≤ N, Realizes (U i) t (F i))
    (hL : ∀ i < N, Realizes (low (M^2) (U i)) t (L i))
    (hη : ∀ i < N, Bounded (domain e) m B (fun z => η (i+1) z.1)) :
    Bounded (domain e) m (Real.exp (-60000*M)) (Primitive.total N η F L) := by
  have hρp : 0 ≤ ρ := by
    by_contra! h
    have h' : ρ*M < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  refine Primitive.total_bound (a := fun i => (1/2:ℝ)^i) he hN hM hρ hA
    (zero_le_one.trans hB) hcost (fun _ _ => by positivity) le_rfl ?_ ?_ hη ?_
  · exact Primitive.geometric N
  · apply (fixed_bound he he' hw (hF N le_rfl)).enlarge
    refine (hU N le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_left hA
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB)
  · intro i hi
    apply (fixed_discard he he' hw (sq_nonneg M) (div_nonneg hρp (by norm_num)) hρ'
      (hF i hi.le) (hL i hi)).enlarge
    rw [show -(ρ/2*M^2) = -ρ*M^2/2 by ring]
    exact (mul_right_comm (2^m*W.w t) (Real.exp (-ρ*M^2/2)) ‖U i‖).le.trans
      ((mul_le_mul_of_nonneg_right (hU i hi.le) (Real.exp_pos _).le).trans_eq
        (mul_right_comm A ((1/2:ℝ)^i) _))

end GsqgSingular.LateProfile.Lattice
