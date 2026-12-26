/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Capped

@[expose] public section

/-!
# The complete capped lattice path space

A frequency carries a closed space of compatible weighted jets.
An ℓ¹ sum of these spaces gives exactly the supremum-inside-sum norm.
A coefficient can be read and inserted at every frequency, with no
choice of representatives and no spatial truncation.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {W : Weights T} {K : ℝ≥0∞} {G : Grid}

def compatible (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) (k : ℝ) :
    Submodule ℂ (Weights.PairSpace T E m) where
  carrier := {u | W.encode k (W.decode u) = u}
  zero_mem' := by simp [Weights.decode, Weights.encode]
  add_mem' := by
    intro u v hu hv
    change W.encode k (W.decode u) = u at hu
    change W.encode k (W.decode v) = v at hv
    change W.encode k (W.decode (u+v)) = u+v
    rw [Weights.decode_add, Weights.encode_add, hu, hv]
  smul_mem' := by
    intro c u hu
    change W.encode k (W.decode u) = u at hu
    change W.encode k (W.decode (c • u)) = c • u
    rw [Weights.decode_smul, Weights.encode_smul, hu]

abbrev Fiber (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) (k : ℝ) :=
  ↥(compatible W E m k)

instance (k : ℝ) : CompleteSpace (Fiber W E m k) := by
  have hc : IsClosed (compatible W E m k : Set (Weights.PairSpace T E m)) :=
    isClosed_eq ((W.encode_continuous k).comp W.decode_continuous) continuous_id
  exact hc.completeSpace_coe

def enter (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) (k : ℝ) :
    C(T, Jet E m) →ₗ[ℂ] Fiber W E m k where
  toFun u := ⟨W.encode k u, by
    change W.encode k (W.decode (W.encode k u)) = W.encode k u
    rw [Weights.decode_encode]⟩
  map_add' u v := Subtype.ext (W.encode_add k u v)
  map_smul' c u := Subtype.ext (W.encode_smul k c u)

def read (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) (k : ℝ) :
    Fiber W E m k →L[ℂ] C(T, Jet E m) where
  toFun u := W.decode u.val
  map_add' u v := W.decode_add u.val v.val
  map_smul' c u := W.decode_smul c u.val
  cont := W.decode_continuous.comp continuous_subtypeVal

@[simp] theorem read_enter (k : ℝ) (v : C(T, Jet E m)) :
    read W E m k (enter W E m k v) = v := W.decode_encode k v

@[simp] theorem enter_read (k : ℝ) (v : Fiber W E m k) :
    enter W E m k (read W E m k v) = v := Subtype.ext v.property

instance (k : ℝ) : IsBoundedSMul ℂ (Fiber W E m k) :=
  IsBoundedSMul.of_norm_smul_le (α := ℂ) (β := Fiber W E m k) (fun c u => norm_smul_le c u.val)

/-- The full spectrum, with K = ∞ allowed. -/
abbrev Space (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  lp (fun j => Fiber (atFreq W K (G.freq j)) E m (G.freq j)) 1

instance : NormedSpace ℂ (Space G K W E m) where
  norm_smul_le c u := lp.norm_const_smul_le one_ne_zero c u

def atIndex (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) (j : ℤ) : Space G K W E m →L[ℂ] C(T, Jet E m) :=
  (read (atFreq W K (G.freq j)) E m (G.freq j)).comp (lp.evalCLM ℂ
    (fun i => Fiber (atFreq W K (G.freq i)) E m (G.freq i)) 1 j)

def coeff (u : Space G K W E m) (j : ℤ) : C(T, Jet E m) := atIndex G K W E m j u

/-- A single mode with an arbitrary continuous jet path. -/
def place (G : Grid) (K : ℝ≥0∞) (W : Weights T) (j : ℤ) :
    C(T, Jet E m) →ₗ[ℂ] Space G K W E m :=
  (lp.singleContinuousLinearMap ℂ
    (fun i => Fiber (atFreq W K (G.freq i)) E m (G.freq i)) 1 j).toLinearMap.comp
    (enter (atFreq W K (G.freq j)) E m (G.freq j))

theorem norm_place (G : Grid) (K : ℝ≥0∞) (W : Weights T) (j : ℤ) (v : C(T, Jet E m)) :
    ‖place G K W j v‖ = weight W K (G.freq j) v := by
  change ‖lp.single (E := fun i => Fiber (atFreq W K (G.freq i)) E m (G.freq i))
    1 j (enter (atFreq W K (G.freq j)) E m (G.freq j) v)‖ = _
  rw [lp.norm_single zero_lt_one]
  exact (atFreq W K (G.freq j)).norm_encode _ _

theorem coeff_place (G : Grid) (K : ℝ≥0∞) (W : Weights T) (j : ℤ) (v : C(T, Jet E m))
    (i : ℤ) : coeff (place G K W j v) i = if i = j then v else 0 := by
  change read _ _ _ (G.freq i) (lp.single
    (E := fun l => Fiber (atFreq W K (G.freq l)) E m (G.freq l))
    1 j (enter (atFreq W K (G.freq j)) E m (G.freq j) v) i) = _
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl, lp.single_apply_self, read_enter]
  · rw [ite_eq_right hi, lp.single_apply_ne _ _ _ hi, map_zero]

theorem norm_index (u : Space G K W E m) (j : ℤ) :
    ‖u j‖ = weight W K (G.freq j) (coeff u j) := by
  let V := atFreq W K (G.freq j)
  change ‖u j‖ = V.envelope (G.freq j) (read V E m (G.freq j) (u j))
  rw [← Weights.norm_encode]
  exact (congrArg norm (show V.encode (G.freq j) (V.decode (u j).val) = (u j).val
    from (u j).property)).symm

theorem hasSum_weight (u : Space G K W E m) :
    HasSum (fun j => weight W K (G.freq j) (coeff u j)) ‖u‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, norm_index] using
    (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) u)

/-- Formula (nl:mass) for both finite and infinite caps. -/
theorem norm_eq (u : Space G K W E m) :
    ‖u‖ = ∑' j : ℤ, ⨆ t, Real.exp (W.ρ t * height K (G.freq j)) / W.w t *
        A (W.ω t) (G.freq j) (coeff u j t) := by
  simpa only [weight_eq] using (hasSum_weight u).tsum_eq.symm

theorem hasSum_place (u : Space G K W E m) :
    HasSum (fun j => place G K W j (coeff u j)) u := by
  have he (j : ℤ) : place G K W j (coeff u j) =
      lp.single (E := fun i => Fiber (atFreq W K (G.freq i)) E m (G.freq i)) 1 j (u j) := by
    change lp.single (E := fun i => Fiber (atFreq W K (G.freq i)) E m (G.freq i)) 1 j
      (enter _ _ _ _ (read _ _ _ _ (u j))) = _
    rw [enter_read]
  simp only [he]
  exact lp.hasSum_single ENNReal.one_ne_top _

theorem ext {u v : Space G K W E m} (he : ∀ j, coeff u j = coeff v j) : u = v := by
  have h := hasSum_place u
  simp only [he] at h
  exact h.unique (hasSum_place v)

end GsqgSingular.Horizontal.Capped
