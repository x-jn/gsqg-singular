/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileCost
public import GsqgSingular.Horizontal.MixedPath
public import GsqgSingular.Horizontal.LatticeDiff
public import GsqgSingular.Horizontal.LatticeProjection
public import GsqgSingular.Horizontal.LatticePhysical
public import GsqgSingular.Horizontal.GraphContinuous
public import GsqgSingular.GraphLevelResponseSpatial

@[expose] public section

/-!
# From the capped lattice to the discarded spatial derivative bounds

The low projection includes the zero mode and frequencies exactly at
the cap. Only the unweighted analytic radius is used for the spatial
tail. No estimate of that tail in the original capped norm is needed.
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
    {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ} {R d : ℝ}

/-- The multiplier 1_{|k|≤R}, including k=0. -/
def low (R : ℝ) (u : Space G (ENNReal.ofReal R) W E m) :=
  (project G (ENNReal.ofReal R) W {j | |G.freq j| ≤ R}).map E m u

theorem tail_norm (hR : 0 ≤ R) (hd : 0 ≤ d) (hρ : ∀ t, d ≤ W.ρ t)
    (u : Space G (ENNReal.ofReal R) W E m) :
    ‖plain G (ENNReal.ofReal R) W E m (u - low R u)‖ ≤ Real.exp (-(d*R)) * ‖u‖ := by
  let M := high G (ENNReal.ofReal R) (U := W) (W := removeRadius W)
    hd hR (fun _ => le_rfl) (fun t => by
      change 0 + d ≤ W.ρ t
      simpa only [zero_add] using hρ t) (fun _ => le_rfl)
  have hcost : M.cost = Real.exp (-(d*R)) := by
    change Real.exp (-(d*Capped.height (ENNReal.ofReal R) R)) = _
    rw [height_finite hR,abs_of_nonneg hR,min_self]
  let f := fun j => (removeRadius W).envelope (G.freq j) (coeff (u-low R u) j)
  let g := fun j => Real.exp (-(d*R)) * weight W (ENNReal.ofReal R) (G.freq j) (coeff u j)
  have hs : HasSum g (Real.exp (-(d*R)) * ‖u‖) := (hasSum_weight u).mul_left _
  have hp (j : ℤ) : 0 ≤ f j := Weights.envelope_nonneg _ _ _
  have h (j : ℤ) : f j ≤ g j := by
    unfold f g low
    rw [coeff_sub, project_coeff]
    by_cases hj : |G.freq j| ≤ R
    · rw [indicator_of_mem (show j ∈ {i | |G.freq i| ≤ R} from hj),
        sub_self, Weights.envelope_zero]
      exact mul_nonneg (Real.exp_pos _).le (weight_nonneg _ _ _ _)
    · rw [indicator_of_notMem (show j ∉ {i | |G.freq i| ≤ R} from hj),sub_zero]
      have hM : M.scalar j = 1 := ite_eq_left (le_of_not_ge hj)
      have hh := M.weight_bound j (coeff u j)
      rw [hM, one_smul, hcost] at hh
      exact (removeRadius_le (removeRadius W) (ENNReal.ofReal R) (G.freq j) (coeff u j)).trans hh
  rw [first_norm]
  simp only [plain_coeff]
  exact hasSum_le h (Summable.of_nonneg_of_le hp h hs.summable).hasSum hs

variable {K : ℝ≥0∞} {e : ℝ} {f g : Field}
    {u v : Space G K W (VerticalJet.domain e) m} {t : T}

def Realizes (u : Space G K W (VerticalJet.domain e) m) (t : T) (f : Field) :=
  ∀ z : Point, z.2 ∈ VerticalJet.domain e →
    (Horizontal.value 0 (synth G K W (VerticalJet.domain e) m z.1 t u) z.2).re = f z

theorem realizes_of_represents (h : Represents u t f) : Realizes u t f := by
  intro z hz
  rw [h z hz,Complex.ofReal_re]

theorem Realizes.sub (hu : Realizes u t f) (hv : Realizes v t g) :
    Realizes (u-v) t (f-g) := by
  intro z hz
  change _ = f z - g z
  rw [map_sub,Horizontal.value_sub,Pi.sub_apply,Complex.sub_re,hu z hz,hv z hz]

section Clock
variable {S : ℝ} {V : Weights (J S)} {s : J S} {x : Space G K V (VerticalJet.domain e) m}

theorem Realizes.regular (he : 0 < e) (he' : e ≤ 1/10)
    (hw : V.ω s = 1) (hu : Realizes x s f) :
    Bounded (domain e) m (2^m * V.w s * ‖plain G K V (VerticalJet.domain e) m x‖) f := by
  have hS := s.property.1.trans s.property.2
  have hb := rescaled_bound hS he he' (plain G K V (VerticalJet.domain e) m x) s
  apply hb.congr
  intro z hz
  have hz' : z.2 ∈ VerticalJet.domain e := bands_eq_domain e ▸
    (show z.2 ∈ bands e from hz.2)
  have hw' : (removeRadius V).ω s = 1 := hw
  simp only [rescale,column,projIcc_of_mem hS s.property,hw',one_mul,synth_plain]
  exact (hu z hz').symm

theorem Realizes.bound (he : 0 < e) (he' : e ≤ 1/10)
    (hw : V.ω s = 1) (hu : Realizes x s f) :
    Bounded (domain e) m (2^m * V.w s * ‖x‖) f :=
  (hu.regular he he' hw).enlarge (mul_le_mul_of_nonneg_left
    (extension_norm (fun k w => removeRadius_le V K k w) x)
    (mul_nonneg (by positivity) (V.w_pos s).le))

theorem discarded (he : 0 < e) (he' : e ≤ 1/10)
    (hw : V.ω s = 1) (hR : 0 ≤ R) (hd : 0 ≤ d) (hρ : ∀ a, d ≤ V.ρ a)
    {U : Space G (ENNReal.ofReal R) V (VerticalJet.domain e) m}
    (hu : Realizes U s f) (hv : Realizes (low R U) s g) :
    Bounded (domain e) m (2^m * V.w s * Real.exp (-(d*R)) * ‖U‖) (f-g) := by
  apply ((hu.sub hv).regular he he' hw).enlarge
  rw [mul_assoc (2^m * V.w s)]
  exact mul_le_mul_of_nonneg_left (tail_norm hR hd hρ U)
    (mul_nonneg (by positivity) (V.w_pos _).le)

end Clock
end GsqgSingular.LateProfile.Lattice
